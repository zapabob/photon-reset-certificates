"""Post hoc check of the interval reduction on the published three-step domains."""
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
    "PhotonIntervalPiercing": "d9c2e21fd7ce6e25e6f2fe37499f242f0fa5fa23833dddd197db1fbeb9abfbc9",
}
ANALYSIS = {
    "deterministic_plan.md": "ce5275568839c0ea2c849d233377e30bef2255b8e28aeedc4e1784c0ca72956d",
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
        (work / "PiercingTest.lean").write_bytes(driver)
        return run("-j", "5", "--run", "PiercingTest.lean")


WORDS = tuple(product((0, 1), repeat=3))
CONTROL = (3, (0, 2, 0, 0), (3, 2, 0), (1, 1, 1), (0, 0, 0))


def digits(xs):
    return "".join(str(int(x)) for x in xs)


def admissible(model):
    r0, eta, cap, gain, inc = model
    return r0 >= eta[0] and all(
        eta[t] <= cap[t] and eta[t + 1] <= eta[t] * gain[t] + inc[t] for t in range(3)
    )


def direct(model, word):
    """One complete trajectory even if an intermediate test fails."""
    r, eta, cap, gain, inc = model
    arrivals, chosen, passed = [], [], []
    for t, action in enumerate(word):
        arrivals.append(r)
        if action:
            r = eta[t]
        chosen.append(r)
        passed.append(r <= cap[t])
        r = r * gain[t] + inc[t]
    return arrivals, chosen, passed


def record(model, stats):
    """Compare direct threshold trajectories with sets of interval points."""
    legal = stats is not None
    r0, eta, cap, gain, inc = model
    key = str(r0) + digits(eta) + digits(cap) + digits(gain) + digits(inc)
    fields = ["S" if legal else "C", key]
    paths = {word: direct(model, word) for word in WORDS}
    base = paths[0, 0, 0][1]
    success_sets, domains, demands = [], [], set()
    for t in range(3):
        # Read the result of every possible single restoration from the
        # enumerated words. Do not assume successful times form an interval.
        radii = [paths[tuple(int(i == s) for i in range(3))][1][t] for s in range(t + 1)]
        successes = {s for s, r in enumerate(radii) if r <= cap[t]}
        require(t in successes, ("unsafe restoration", key, t))
        lo = min(successes)
        interval = set(range(lo, t + 1))
        required = base[t] > cap[t]
        if required:
            demands.add(t)
        success_sets.append(successes)
        domains.append(interval)
        mask = digits(s in successes for s in range(t + 1))
        fields.append(f"{base[t]}{int(required)}{lo}/{digits(radii)}/{mask}")
        if legal:
            require(interval == successes, ("noninterval", key, t, successes))
            stats["left_endpoints"] += 1
            stats["single_reset_comparisons"] += len(radii)
            stats["required_intervals"] += required

    # Compute the direct greedy path by selection among all action words.
    greedy, = [w for w, (incoming, _, _) in paths.items()
               if all(w[t] == (r > cap[t]) for t, r in enumerate(incoming))]
    selected = set()
    for t in sorted(demands):
        if domains[t].isdisjoint(selected):
            selected.add(t)
    endpoints = tuple(int(t in selected) for t in range(3))
    if legal:
        require(greedy == endpoints, ("greedy mismatch", key, greedy, endpoints))
        stats["greedy_decisions"] += 3
        stats["greedy_restorations"] += sum(greedy)

    feasible, piercing = set(), set()
    records = {}
    for w, (incoming, chosen, passed) in paths.items():
        resets = {i for i, bit in enumerate(w) if bit}
        prior = [bool((domain - {t}) & resets) for t, domain in enumerate(domains)]
        hit = [t not in demands or bool(domain & resets) for t, domain in enumerate(domains)]
        if all(passed):
            feasible.add(w)
        if all(hit):
            piercing.add(w)
        records[w] = "/".join(digits(x) for x in (w, incoming, chosen, passed, prior, hit))
        if legal:
            require(passed == hit, ("decision mismatch", key, w))
            require(all((incoming[t] <= cap[t]) == (t not in demands or prior[t]) for t in range(3)),
                    ("arrival mismatch", key, w))
            stats["action_words"] += 1
            stats["fixed_word_decisions"] += 3

    fields.append(records[greedy])
    fields.extend(records[w] for w in WORDS)
    control = None
    if legal:
        require(feasible == piercing and greedy in feasible, ("policy mismatch", key))
        require(sum(greedy) == min(map(sum, piercing)), ("nonminimal greedy", key))
        stats["feasible_words"] += len(feasible)
        stats["piercing_words"] += len(piercing)
        stats["models_by_greedy_count"][sum(greedy)] += 1
    else:
        false_positives = sorted(piercing - feasible)
        require(success_sets[2] == {0, 2} and false_positives == [(0, 1, 0), (1, 1, 0)], key)
        require(endpoints == (0, 1, 0) and greedy == (0, 1, 1) and not (feasible - piercing), key)
        control = dict(model=key, successful_times_at_2=sorted(success_sets[2]),
                       false_positive_words=[digits(w) for w in false_positives],
                       right_endpoint_word=digits(endpoints), direct_greedy_word=digits(greedy))
    return (" ".join(fields) + "\n").encode("ascii"), control


def verify(raw, saved):
    stream = io.BytesIO(raw)
    oracle = hashlib.sha256()
    stats = dict(parameter_tuples=0, legal_models=0, left_endpoints=0, single_reset_comparisons=0,
                 required_intervals=0, greedy_decisions=0, greedy_restorations=0, action_words=0,
                 fixed_word_decisions=0, feasible_words=0, piercing_words=0, models_by_greedy_count=[0]*4)

    def check_line(expected):
        actual = stream.readline()
        if actual != expected:
            raise ValueError(f"expected {expected!r}, Lean emitted {actual!r}")
        oracle.update(expected)

    for model in product(range(4), product(range(2), repeat=4), product(range(3), repeat=3), WORDS, WORDS):
        stats["parameter_tuples"] += 1
        if admissible(model):
            stats["legal_models"] += 1
            check_line(record(model, stats)[0])
    require(not admissible(CONTROL), "Control should violate the floor condition")
    expected, control = record(CONTROL, None)
    check_line(expected)
    require(not stream.read(1), "Extra Lean record")
    require(oracle.hexdigest() == digest(raw), "Digest mismatch")
    for observed, previous in [
        ("parameter_tuples", "parameter_tuples"), ("legal_models", "legal_models"),
        ("action_words", "full_trajectories"), ("feasible_words", "feasible_full_trajectories"),
        ("models_by_greedy_count", "models_by_minimum_resets_0_to_3"),
    ]:
        require(stats[observed] == saved[previous], (observed, stats[observed], saved[previous]))
    return dict(coverage=stats, outside_domain_control=control,
                streams=dict(lean_sha256=digest(raw), oracle_sha256=oracle.hexdigest(),
                             records=stats["legal_models"]+1, bytes=len(raw)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--proofs", type=Path, default=ROOT.parent / "proofs")
    parser.add_argument("--analysis", type=Path, default=ROOT.parent / "analysis")
    parser.add_argument("--reuse", type=Path, help="Optional trusted local audit build of the proof files")
    opts = parser.parse_args()
    saved = {name: checked(opts.analysis / name, sha) for name, sha in ANALYSIS.items()}
    driver = (ROOT / "PiercingTest.lean").read_bytes()
    checks = verify(execute(opts, driver), json.loads(saved["deterministic_results.json"])["schedules"])
    report = dict(status="PASS", design="post hoc deterministic check", in_domain_discrepancies=0,
                  lean_version="4.36.0", lean_commit=LEAN_COMMIT, inputs_sha256=ANALYSIS,
                  modules_sha256=MODULES, driver_sha256=digest(driver),
                  runner_sha256=digest(Path(__file__).read_bytes()), **checks)
    data = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("ascii")
    target = ROOT / "piercing_results.json"
    if target.exists():
        require(target.read_bytes() == data, "Saved result differs")
    else:
        with target.open("xb") as output:
            output.write(data)
    print("PASS", checks["streams"]["records"], "records", checks["streams"]["lean_sha256"])
    print("piercing_results.json", digest(data))


if __name__ == "__main__":
    main()
