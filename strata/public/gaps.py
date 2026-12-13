"""Offline: python -I -B gaps.py. Live: python -I -B gaps.py --collect NEW_DIR.
Live collection requires a local Windows Strata service, an idle matching model
and STRATA_API_KEY in the environment. No generation takes place by default.
"""
import ctypes
from decimal import Decimal
import hashlib
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import shutil
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "plan.json": "8ba93a6a0c9dd7c66992ba4509e2bcfa07823601f66dde17f23742a3006c1893",
    "PROTOCOL.md": "c6b4dbb3574e3f3a9f561e561e5a6696ac5d4d0010dee5f6a59d76123d492179",
}


class Stop(Exception):
    """Only fixed, non-identifying diagnostics."""


def check(ok, reason):
    if not ok:
        raise Stop(reason)


def plan():
    for name, digest in EXPECTED.items():
        data = (HERE / name).read_bytes().replace(b"\r\n", b"\n")
        check(hashlib.sha256(data).hexdigest() == digest, "plan_changed")
    return json.loads((HERE / "plan.json").read_bytes())


def encode(row):
    return json.dumps(row, separators=(",", ":"), sort_keys=True, allow_nan=False)


class Monitor:
    """Leave RAM, commit and free disk headroom before any call."""
    def __init__(self):
        self.low = None
        self.end = threading.Event()
        self.failed = False

    def loop(self):
        try:
            while True:
                v = (ctypes.c_ulonglong * 8)()
                v[0] = 64
                if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(v)):
                    raise OSError
                free = [v[2], v[4], shutil.disk_usage("H:/").free, shutil.disk_usage("C:/").free]
                now = [x // 1048576 for x in free]
                self.low = list(map(min, self.low or now, now))
                # Extra 512 MiB above the fixed 3, 4, 10 and 5 GiB floors.
                if any(v <= x + 512 for v, x in zip(now, (3072, 4096, 10240, 5120))):
                    self.failed = True
                if self.end.wait(.25):
                    return
        except Exception:
            self.failed = True

    def check(self):
        check(self.low and not self.failed, "resource_guard")


def request(key, route, payload=None):
    conn = HTTPConnection("127.0.0.1", 8080, timeout=40 if payload else 5)
    try:
        headers = {"Authorization": "Bearer " + key, "Content-Type": "application/json"}
        conn.request("POST" if payload else "GET", route, encode(payload) if payload else None, headers)
        response = conn.getresponse()
        raw = response.read(65537)
        check(len(raw) <= 65536, "oversize")
        if response.status != 200:
            category = "http_" + str(int(response.status))
            if b"logprobs" in raw.lower():
                category += "_logprobs"
                for marker in (b"parallel", b"qwen4", b"split", b"unsupported"):
                    if marker in raw.lower():
                        category += "_" + marker.decode()
            raise Stop(category)
        return json.loads(raw, parse_float=Decimal), hashlib.sha256(raw).hexdigest()
    finally:
        conn.close()


def micro(value):
    if isinstance(value, bool) or not isinstance(value, (int, Decimal)):
        return None
    v = Decimal(value)
    if not v.is_finite() or v > 0 or v < -1000000:
        return None
    scaled = v * 1_000_000
    return int(scaled) if scaled == int(scaled) else None


def byte_key(entry):
    b = entry.get("bytes")
    return b if isinstance(b, list) and all(type(v) is int and 0 <= v <= 255 for v in b) else None


def reduce_reply(q, answer):
    check(len(answer["choices"]) == 1, "malformed_choices")
    choice = answer["choices"][0]
    finish = choice.get("finish_reason")
    check(finish in ("stop", "length"), "unexpected_finish")
    usage = (answer.get("usage") or {}).get("completion_tokens")
    check(usage is None or (type(usage) is int and usage >= 0), "bad_usage")
    lp = choice.get("logprobs") or {}
    check(isinstance(lp.get("content"), list), "missing_logprobs")
    entries = lp["content"]
    check(len(entries) <= 8, "unexpected_positions")
    check(entries or not (choice.get("message") or {}).get("content"), "missing_content_logprobs")
    scores = []
    for i, entry in enumerate(entries, 1):
        top = entry.get("top_logprobs")
        check(isinstance(top, list) and len(top) == 2, "missing_top_two")
        first, second = top
        u, v = micro(first.get("logprob")), micro(second.get("logprob"))
        b1, b2 = byte_key(first), byte_key(second)
        status = "valid"
        if u is None or v is None or u < v or None in (b1, b2) or b1 == b2:
            status = "invalid_pair"
        elif b1 != byte_key(entry) or micro(entry.get("logprob")) != u:
            status = "emitted_mismatch"
        scores.append(dict(position=i, first=u, second=v, status=status))
    return dict(prompt=q, finish=finish, usage=usage, visible=len(entries), entries=scores)


def report(rows):
    config = plan()
    radii = config["eps_micro_nats"]
    check(len(rows) <= len(config["prompts"]), "too_many_replies")
    measured, gaps = [], []
    for q, row in enumerate(rows, 1):
        check(row["prompt"] == q and len(row["entries"]) == row["visible"] <= 8, "bad_rows")
        run = [[0, 0] for _ in radii]
        positions = []
        for i, entry in enumerate(row["entries"], 1):
            check(entry["position"] == i, "bad_index")
            gap = None
            if entry["status"] == "valid":
                a, b = entry["first"], entry["second"]
                check(type(a) is int and type(b) is int and 0 >= a >= b, "bad_score")
                gap = a - b
                gaps.append(gap)
            tests = []
            for j, eps in enumerate(radii):
                passed = [gap is not None and gap > 2 * eps + extra for extra in (0, 1)]
                tests.append(passed)
                for k in range(2):
                    if passed[k] and run[j][k] == i - 1:
                        run[j][k] += 1
            positions.append({**entry, "gap": gap, "pass": tests})
        measured.append({**row, "entries": positions, "initial_runs": run})
    visible = sum(row["visible"] for row in rows)
    return dict(sha256=EXPECTED, service=config["service"], model=config["model"],
                native_version=config["native_version"], prompts=len(rows), visible=visible,
                valid=len(gaps), invalid=visible-len(gaps), eps_micro_nats=radii,
                passed=[[sum(g > 2*eps+extra for g in gaps) for extra in (0, 1)] for eps in radii],
                min_gap=min(gaps, default=None), max_gap=max(gaps, default=None), replies=measured)


def collect(dest, key, identity=lambda: True, audit=lambda note: None):
    config = plan()
    check(bool(key) and os.name == "nt", "local_windows_key_required")
    monitor = Monitor()
    watcher = threading.Thread(target=monitor.loop, daemon=True)
    watcher.start()
    rows = []
    try:
        dest.mkdir(exist_ok=False)
        with (dest / "scores.jsonl").open("x", encoding="utf-8", newline="\n") as stream:
            for q, prompt in enumerate(config["prompts"], 1):
                time.sleep(.75)
                monitor.check()
                check(identity(), "service_changed")
                d, _ = request(key, "/v1/status")
                name = d["model"]
                check(d["service"] == config["service"] and d["engine"] == config["native_version"]
                      and d["loaded"] is True and d["concurrency"]["serving"] == 1
                      and all(k in name.lower().replace("-", "_")
                              for k in ("qwen4", "35b", "a3b", "iq3_s", "trunk")), "wrong_service")
                check(d["activity"]["in_flight"] == 0, "external_demand")
                if q == 1:
                    original = (name, d["started"])
                    start = d["activity"]["requests"]
                check((name, d["started"]) == original, "service_changed")
                check(d["activity"]["requests"] == start + q - 1, "external_demand")
                monitor.check()
                body = dict(config["parameters"], model=name, messages=[dict(role="user", content=prompt)])
                answer, digest = request(key, config["route"], body)
                audit(dict(prompt=q, raw_sha256=digest))
                row = reduce_reply(q, answer)
                stream.write(encode(row) + "\n")
                stream.flush()
                rows.append(row)
                monitor.check()
                print("prompt", q, "visible", row["visible"], flush=True)
    finally:
        monitor.end.set()
        watcher.join()
        audit(dict(minimum_mib=monitor.low, stopped_by_guard=monitor.failed))
    result = report(rows)
    with (dest / "gaps.json").open("x", encoding="utf-8", newline="\n") as f:
        f.write(encode(result) + "\n")
    return result


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--collect":
        result = collect(Path(sys.argv[2]), os.getenv("STRATA_API_KEY"))
    elif len(sys.argv) == 1:
        result = report([json.loads(line) for line in (HERE / "scores.jsonl").read_bytes().splitlines()])
        check(json.loads((HERE / "gaps.json").read_bytes()) == result, "result_mismatch")
    else:
        raise Stop("expected_offline_or_collect")
    print(encode({k: v for k, v in result.items() if k != "replies"}))


if __name__ == "__main__":
    try:
        main()
    except Stop as exc:
        sys.exit(str(exc))
    except Exception as exc:
        sys.exit(type(exc).__name__)
