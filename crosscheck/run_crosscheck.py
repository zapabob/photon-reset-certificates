"""Execute the checked Lean definitions and compare every record to an exhaustive oracle."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import shutil
import subprocess
import tempfile
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
# In dependency order. Byte identities also bind all transitive local imports.
MODULES = {
    "PhotonRecGenPeano": "4b2848729cdcb7e2d51169c442739abc9b08a49963b57402ce46b9c8de2613de",
    "PhotonRecGenMargin": "55820d567044ff2747f9ce09dcdecf1fd8a89bda13eea8a933243d80a2ddfa32",
    "PhotonRecGenRobust": "4ded4c77f734120bf82eb02a4a6dd75d310604589d38e0ca908e1311444421d8",
    "PhotonRecGenSchedule": "08beae1a8a792e9820819084ee87c4456c2f66b887f2df8018e8525f3bc208e4",
    "PhotonRecGenPolicy": "ff55764ea35b05751b0a81c7e27c0840d4702221cccf7b45f6762efa3180a01e",
    "PhotonRecGenTrace": "fb3755aac4092fbca3895b94f5533bc372b4bc43c4145220686a8ce8597e8923",
}
ANALYSIS = {
    "deterministic_plan.md": "ce5275568839c0ea2c849d233377e30bef2255b8e28aeedc4e1784c0ca72956d",
    "deterministic_check.py": "d8cbccfe9bb15b93da3800588951f7700f8c961e9e005e4c47156dfc5b28f51c",
    "deterministic_results.json": "614ea9c1111c4d69a42ee8ae18399fd1f7587641394ecc90306cd6682308573e",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def checked(path, sha):
    data = path.read_bytes()
    require(digest(data) == sha, f"Changed input {path.name}")
    return data


def execute(opts, driver):
    """Default to a fresh build. --reuse is only for locally audited build products."""
    exe = shutil.which(opts.lean)
    require(exe, "Missing Lean 4.36.0")
    inputs = {m: checked(opts.proofs / (m + ".lean"), sha) for m, sha in MODULES.items()}
    with tempfile.TemporaryDirectory(dir=ROOT) as fresh:
        work = Path(fresh)
        modules = opts.reuse.resolve() if opts.reuse else work
        env = dict(os.environ, LEAN_PATH=str(modules))

        def run(*args):
            p = subprocess.run([exe, *args], env=env, cwd=work, capture_output=True)
            require(not p.returncode and not p.stderr, (args, p.returncode, p.stderr[:512], p.stdout[:512]))
            return p.stdout.replace(b"\r\n", b"\n")

        version = run("--version").decode("utf-8").strip()
        require("version 4.36.0," in version and LEAN_COMMIT in version, version)
        if opts.reuse:
            audit = json.loads((modules / "report.json").read_bytes())
            require(audit["lean"] == version and audit["theorems"] == audit["empty_reports"], "Audit mismatch")
            for m, sha in MODULES.items():
                require(audit["modules"][m]["sha256"] == sha, f"Audit source mismatch {m}")
                checked(modules / (m + ".lean"), sha)
                require((modules / (m + ".olean")).is_file(), f"Missing {m}.olean")
        else:
            for m, source in inputs.items():
                (work / (m + ".lean")).write_bytes(source)
                log = run("-j", "5", "--root=.", "-o", m + ".olean", m + ".lean")
                require(all(s.endswith(b"does not depend on any axioms") for s in log.splitlines()), m)
        (work / "Crosscheck.lean").write_bytes(driver)
        return run("-j", "5", "--run", "Crosscheck.lean")


class Compare:
    """Require identical LF-terminated lines including the input keys, before hashing."""
    def __init__(self, raw):
        self.lines = io.BytesIO(raw)
        self.lean_hash = digest(raw)
        self.oracle = hashlib.sha256()
        self.parts = {c: hashlib.sha256() for c in "BTSC"}
        self.counts = dict.fromkeys(self.parts, 0)

    def row(self, kind, *fields):
        expected = (kind + " " + " ".join(fields) + "\n").encode("ascii")
        actual = self.lines.readline()
        self.counts[kind] += 1
        if actual != expected:
            raise ValueError(f"{kind} row {self.counts[kind]} expected {expected!r}, got {actual!r}")
        self.oracle.update(expected)
        self.parts[kind].update(actual)

    def finish(self):
        require(not self.lines.read(1), "Extra Lean record")
        require(self.counts == dict(B=465, T=28393, S=31176, C=2), self.counts)
        require(self.lean_hash == self.oracle.hexdigest(), "Digest mismatch")
        return dict(lean_sha256=self.lean_hash, oracle_sha256=self.oracle.hexdigest(),
                    records=sum(self.counts.values()), groups={
                        k: dict(records=n, sha256=self.parts[k].hexdigest()) for k, n in self.counts.items()
                    })


def csv(values):
    return ",".join(map(str, values))


def group(keys):
    return ";".join(keys) or "-"


def first_loss(scores):
    return next((j for j, v in enumerate(scores[1:]) if scores[0] <= v), None)


def earliest(losses):
    return next(((t, j) for t, j in enumerate(losses) if j is not None), None)


def alphabet(levels, radii):
    for width in range(1, 4):
        for scores in product(range(levels), repeat=width):
            for e in range(radii):
                # Build each allowed set from the defining absolute-distance relation.
                allowed = [tuple(y for y in range(x + e + 1) if abs(x - y) <= e) for x in scores]
                losses = tuple(first_loss(row) for row in product(*allowed))
                corner = (min(allowed[0]), *(max(a) for a in allowed[1:]))
                yield (*scores, e), corner, losses


def check_boxes(compare, controls):
    stats = dict(references=0, robust=0, rejected=0, concrete=0, concrete_with_nonwin=0,
                 clipped_winner_references=0)
    for row, corner, losses in alphabet(5, 3):
        j = min((i for i in losses if i is not None), default=None)
        require(first_loss(corner) == j, ("corner", row))
        ok = j is None
        compare.row("B", csv(row), str(ok).lower(), "-" if ok else str(j), csv(corner))
        stats["references"] += 1
        stats["robust" if ok else "rejected"] += 1
        stats["concrete"] += len(losses)
        stats["concrete_with_nonwin"] += len(losses) - losses.count(None)
        stats["clipped_winner_references"] += row[0] < row[-1]
        if row == (2, 1, 1):
            shifts = [[v + d for v in row[:-1]] for d in (-1, 0, 1)]
            controls["correlated"] = dict(shifts=shifts, box_passes=ok,
                                          all_preserve_order=all(u > v for u, v in shifts))
        if row == (3, 1, 1):
            controls["tie"] = dict(corner=list(corner), strict_passes=ok,
                                   weak_passes=corner[0] >= corner[1])
        if row == (1, 0, 2):
            controls["clipped"] = dict(corner=list(corner), strict_passes=ok)
    return stats


def check_traces(compare):
    rows = list(alphabet(4, 2))
    stats = dict(by_horizon=[], concrete=0, concrete_with_nonwin=0, references=0, rejected=0, robust=0)
    for n in range(3):
        sizes = dict(length=n, concrete=0, references=0)
        for trace in product(rows, repeat=n):
            keys = group(csv(row) for row, _, _ in trace)
            corners = group(csv(c) for _, c, _ in trace)
            first = None
            # One slot per concrete row, retaining duplicates after an early rejection.
            for losses in product(*(a for _, _, a in trace)):
                sizes["concrete"] += 1
                bad = earliest(losses)
                if bad is not None:
                    stats["concrete_with_nonwin"] += 1
                    if first is None or bad < first:
                        first = bad
            require(earliest(first_loss(c) for _, c, _ in trace) == first, ("joint corner", keys))
            ok = first is None
            compare.row("T", keys, str(ok).lower(), "-" if ok else csv(first), corners)
            stats["robust" if ok else "rejected"] += 1
            sizes["references"] += 1
        stats["concrete"] += sizes["concrete"]
        stats["references"] += sizes["references"]
        stats["by_horizon"].append(sizes)
    return stats


def histories(model):
    initial, floors, limits, gains, increments = model
    for word in product((0, 1), repeat=len(limits)):
        r, count, ok = initial, 0, True
        path = [(count, r, ok)]
        for t, reset in enumerate(word):
            used = floors[t] if reset else r
            count += reset
            ok &= used <= limits[t]
            r = gains[t] * used + increments[t]
            path.append((count, r, ok))
        yield word, path


def compare_schedule(compare, kind, model, states):
    key = group([str(model[0]), *map(csv, model[1:])])
    compare.row(kind, key, group(map(csv, states)))


def check_schedules(compare):
    stats = dict(parameter_tuples=0, legal_models=0, excluded=0, changing_floor_models=0,
                 changing_threshold_models=0, full_trajectories=0, feasible_full_trajectories=0,
                 floor_checks=0, distinct_prefixes=0, distinct_feasible_prefixes=0, prefix_minima=0,
                 feasible_prefix_visits=0, equal_count_prefix_visits=0, models_by_minimum_resets_0_to_3=[0]*4)
    binary = list(product(range(2), repeat=3))
    for model in product(range(4), product(range(2), repeat=4),
                         product(range(3), repeat=3), binary, binary):
        initial, floors, limits, gains, increments = model
        stats["parameter_tuples"] += 1
        if initial < floors[0] or any(floors[t] > limits[t] or
                                     gains[t] * floors[t] + increments[t] < floors[t+1] for t in range(3)):
            stats["excluded"] += 1
            continue
        stats["legal_models"] += 1
        stats["changing_floor_models"] += len(set(floors)) > 1
        stats["changing_threshold_models"] += len(set(limits)) > 1
        paths = dict(histories(model))
        stats["full_trajectories"] += len(paths)
        stats["feasible_full_trajectories"] += sum(path[-1][2] for path in paths.values())
        minima = []
        for t in range(4):
            visits = [path[t] for path in paths.values()]
            require(all(r >= floors[t] for _, r, _ in visits), ("floor", model, t))
            valid = [(c, r) for c, r, ok in visits if ok]
            require(valid, ("no feasible prefix", model, t))
            best = min(valid)
            minima.append(best)
            stats["prefix_minima"] += 1
            stats["floor_checks"] += len(visits)
            stats["feasible_prefix_visits"] += len(valid)
            stats["equal_count_prefix_visits"] += sum(c == best[0] for c, _ in valid)
            stats["distinct_prefixes"] += len({word[:t] for word in paths})
            stats["distinct_feasible_prefixes"] += len({w[:t] for w, p in paths.items() if p[t][2]})
        # Each prefix optimum is independently derived from all feasible prefixes.
        # The threshold rule must also realize all four optima along a single path.
        word = tuple(int(minima[t][1] > limits[t]) for t in range(3))
        require(paths[word] == [(c, r, True) for c, r in minima], ("threshold", model))
        stats["models_by_minimum_resets_0_to_3"][minima[-1][0]] += 1
        compare_schedule(compare, "S", model, minima)
    return stats


def check_controls(compare, controls):
    cases = [
        ("no_floor_step", (3, (0, 2, 0, 0), (3, 2, 0), (1, 1, 1), (0, 0, 0)), (1, 1, 1)),
        ("weighted_cost", (1, (0, 0, 0), (1, 0), (1, 1), (0, 0)), (1, 2)),
    ]
    for name, model, costs in cases:
        paths = dict(histories(model))
        feasible = [w for w, p in paths.items() if p[-1][2]]
        greedy, = [w for w in feasible if all(reset == (paths[w][t][1] > model[2][t])
                                               for t, reset in enumerate(w))]
        compare_schedule(compare, "C", model, [(c, r) for c, r, _ in paths[greedy]])

        def cost(w):
            return sum(x * y for x, y in zip(costs, w))

        best = min(feasible, key=cost)
        controls[name] = dict(greedy=list(greedy), best=list(best), greedy_cost=cost(greedy),
                              minimum_cost=cost(best), minimum_count=min(map(sum, feasible)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--proofs", type=Path, default=ROOT.parent / "proofs")
    parser.add_argument("--analysis", type=Path, default=ROOT.parent / "analysis")
    parser.add_argument("--reuse", type=Path, help="Optional local output directory of proofs/audit.py")
    opts = parser.parse_args()
    saved = {name: checked(opts.analysis / name, sha) for name, sha in ANALYSIS.items()}
    baseline = json.loads(saved["deterministic_results.json"])
    driver = (ROOT / "Crosscheck.lean").read_bytes()
    compare = Compare(execute(opts, driver))
    controls = {}
    for name, result in (("boxes", check_boxes(compare, controls)),
                         ("traces", check_traces(compare)),
                         ("schedules", check_schedules(compare))):
        require(result == baseline[name], (name, result))
    check_controls(compare, controls)
    require(controls == baseline["controls"], controls)
    streams = compare.finish()
    report = dict(verdict="PASS", discrepancies=0, lean_version="4.36.0", lean_commit=LEAN_COMMIT,
                  lean_driver_sha256=digest(driver), python_runner_sha256=digest(Path(__file__).read_bytes()),
                  inputs_sha256=ANALYSIS, modules_sha256=MODULES, streams=streams,
                  coverage=dict(reference_rows=baseline["boxes"]["references"],
                                concrete_rows=baseline["boxes"]["concrete"],
                                reference_traces=baseline["traces"]["references"],
                                concrete_traces=baseline["traces"]["concrete"],
                                legal_models=baseline["schedules"]["legal_models"],
                                action_words=baseline["schedules"]["full_trajectories"],
                                prefix_states=baseline["schedules"]["prefix_minima"],
                                controls=len(controls)))
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("ascii")
    target = ROOT / "crosscheck_results.json"
    if target.exists():
        require(target.read_bytes() == raw, "Result bytes differ from saved snapshot")
    else:
        with target.open("xb") as out:
            out.write(raw)
    print("PASS", streams["records"], "records", streams["lean_sha256"])
    print("crosscheck_results.json", digest(raw))


if __name__ == "__main__":
    main()
