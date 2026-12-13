"""Sample fixed public GGUF byte ranges and compare exact row errors. Python 3.12."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, sqrt
from pathlib import Path
from statistics import median
import struct
import time
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent
REVISION = "3260a77d6f04ad2a5b227b1915b6a1d148140fad"
BASE = "https://huggingface.co/unsloth/Qwen4-35B-A3B-GGUF/resolve/" + REVISION + "/engram/"
N, WIDTH, OFFSET = 160003584, 128, 192
DRAWS = "001ed68305e3663b95c4b68635fde3adf43257b47a79fc7c552d3e0ac01020d9"
# Encoded bytes per row, GGML type, SHA-256 over the 192-byte header (not the file).
FORMATS = {
    "BF16": (256, 30, "ee6bfdfc66ab069cab7fe94b0ecf88dd4dfb3160652da973aca0acc831db967a"),
    "Q8_0": (136, 8, "198a3bedd01952cdff4c840435f241b24f043969b8706f8e64e9a091a276b8eb"),
    "IQ4_NL": (72, 20, "fc55f6977b5fa6c475f4a497de4cde1496212c7a0512718b5146b94e90425127"),
}
GRID = (-127, -104, -83, -65, -49, -35, -22, -10, 1, 13, 25, 38, 53, 69, 89, 113)


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def get_range(kind, start, nbytes):
    size = OFFSET + N * FORMATS[kind][0]
    end = start + nbytes - 1
    need(0 <= start <= end < size, "out of range")
    url = BASE + f"Qwen4-35B-A3B-engram-{kind}.gguf_file"
    request = Request(url, headers={"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"})
    with urlopen(request, timeout=35) as rsp:
        need(rsp.status == 206, "server did not honor Range")
        need(rsp.headers["Content-Range"] == f"bytes {start}-{end}/{size}", "unexpected offset or size")
        blob = rsp.read(nbytes + 1)
        need(len(blob) == nbytes, "wrong response length")
        return blob


def cached(cache, kind, index, fetch):
    width = FORMATS[kind][0]
    start, size = (0, OFFSET) if index == "header" else (OFFSET + index * width, width)
    path = cache / kind / f"{index}.bin"
    if fetch and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        for attempt in range(3):
            try:
                data = get_range(kind, start, size)
                break
            except OSError as exc:
                if attempt == 2:
                    raise RuntimeError(f"{kind} {index} transport failed, rerun same request") from None
                print(kind, index, type(exc).__name__, "retrying identical range", flush=True)
                time.sleep(2 ** (attempt + 1))
        with path.open("xb") as out:
            out.write(data)
    blob = path.read_bytes()
    need(len(blob) == size, "incorrect cache length")
    return blob


def header(kind, blob):
    width, code, digest = FORMATS[kind]
    need(sha256(blob).hexdigest() == digest, "header changed")
    need(struct.unpack_from("<4sIQQ", blob) == (b"GGUF", 3, 1, 3), "unexpected GGUF")
    name = b"per_layer_token_embd.weight"
    start = blob.index(struct.pack("<Q", len(name)) + name) + 8 + len(name)
    need(struct.unpack_from("<IQQIQ", blob, start) == (2, WIDTH, N, code, 0), "tensor mismatch")
    need((start + 32 + 31) // 32 * 32 == OFFSET, "alignment")
    return dict(header_sha256=digest, bytes_per_row=width, table_bytes=width * N, file_bytes=width * N + OFFSET)


def decode(kind, blob):
    need(len(blob) == FORMATS[kind][0], "row length")
    if kind == "BF16":
        raw = b"".join(b"\0\0" + blob[i : i + 2] for i in range(0, len(blob), 2))
        return list(map(Fraction, struct.unpack("<128f", raw)))
    values = []
    if kind == "Q8_0":
        for scale, *codes in struct.iter_unpack("<e32b", blob):
            values.extend(Fraction(scale) * code for code in codes)
    else:
        for scale, *codes in struct.iter_unpack("<e16B", blob):
            for shift in (0, 4):
                values.extend(Fraction(scale) * GRID[(code >> shift) & 15] for code in codes)
    need(len(values) == WIDTH, "invalid decoded width")
    return values


def errors(blobs):
    reference = decode("BF16", blobs["BF16"])
    sse = {"BF16": sum(x * x for x in reference)}
    for key in ("Q8_0", "IQ4_NL"):
        sse[key] = sum((x - y) ** 2 for x, y in zip(reference, decode(key, blobs[key]), strict=True))
    return sse


def sign(a, b):
    return min(Fraction(1), Fraction(2 * sum(comb(a + b, j) for j in range(min(a, b) + 1)), 2 ** (a + b)))


def audit(cache, fetch):
    draws = (ROOT / "draws.json").read_bytes()
    need(sha256(draws).hexdigest() == DRAWS, "changed draws")
    ids = json.loads(draws)
    need(len(ids) == 32 and all(type(i) is int and 0 <= i < N for i in ids), "wrong draw")
    fmt = {k: header(k, cached(cache, k, "header", fetch)) for k in FORMATS}
    rows, win, loss, zero = [], 0, 0, 0
    relative = {"Q8_0": [], "IQ4_NL": []}
    for index in ids:
        blobs = {k: cached(cache, k, index, fetch) for k in FORMATS}
        ss = errors(blobs)
        win += ss["Q8_0"] < ss["IQ4_NL"]
        loss += ss["Q8_0"] > ss["IQ4_NL"]
        if ss["BF16"]:
            for name in relative:
                relative[name].append(sqrt(ss[name] / ss["BF16"]))
        else:
            zero += 1
        rows.append(dict(id=index, sha256={k: sha256(b).hexdigest() for k, b in blobs.items()}, sse={k: str(v) for k, v in ss.items()}))
        if fetch:
            print(len(rows), "rows cached", flush=True)
    return dict(
        revision=REVISION,
        draws_sha256=DRAWS,
        formats=fmt,
        rows=rows,
        q8_better=win,
        iq4_better=loss,
        ties=len(rows) - win - loss,
        zero_reference=zero,
        median_relative_l2={k: None if zero else round(median(x), 12) for k, x in relative.items()},
        p_two_sided=str(sign(win, loss)),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", required=True, type=Path)
    p.add_argument("--fetch", action="store_true", help="fetch missing slices from the pinned revision")
    action = p.add_mutually_exclusive_group(required=True)
    action.add_argument("--out", type=Path)
    action.add_argument("--verify", type=Path)
    args = p.parse_args()
    result = audit(args.cache, args.fetch)
    if args.out:
        with args.out.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write("\n")
    else:
        need(json.loads(args.verify.read_bytes()) == result, "result mismatch")
    print({k: v for k, v in result.items() if k not in ("rows", "formats")})


if __name__ == "__main__":
    main()
