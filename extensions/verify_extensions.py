"""Check the eight proof receipts cited by the paper, offline.

The default reads the receipts and source files only. Add --manifest to
require their inclusion and the row audit in the release. Add --lean PATH to replay all eight
groups using local Coq or an existing --coq-image. The runners stage their
sources in temporary directories and recheck each import in both kernels.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
# Each extended receipt includes its earlier results. Count each module once.
# Entry fields are directory, runner option, receipt, modules in build order,
# and expected numbers of Lean theorems, Coq theorems and shared definitions.
GROUPS = (
    (
        "speculative",
        "--with-greedy",
        "verification-greedy.json",
        ("SpeculativePrefix", "PrefixKV", "CausalJacobi", "PublishedRows", "GreedyPacking"),
        (58, 58, 40),
    ),
    ("engram", "--with-cone", "verification-cone.json", ("TableGap", "PrefixCone"), (10, 10, 11)),
    ("residual-mix", None, "verification.json", ("ResidualMix",), (32, 32, 10)),
    ("rank16/statistics/control", None, "verification.json", ("HolmControl",), (30, 30, 13)),
    ("rank16", None, "verification.json", ("Rank16", "ScaleSharp", "Extrema"), (37, 33, 11)),
    ("rank16/statistics", None, "verification.json", ("Holm180",), (26, 26, 16)),
    ("scan", None, "verification.json", ("ReachScan",), (5, 5, 7)),
    ("rank16/route", None, "verification.json", ("Route16",), (27, 27, 25)),
)
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    need(len(result) == len(pairs), "duplicate JSON key")
    return result


def compare(path, expected):
    receipt = json.loads(path.read_bytes(), object_pairs_hook=unique)
    # The archived run was on Windows. Only the Lean target triple may vary.
    version = receipt.pop("lean_version")
    need(
        re.fullmatch(r"Lean \(version 4\.36\.0, [^,]+, commit " + COMMIT + r", Release\)", version),
        f"{path}: unexpected Lean build",
    )
    for key in sorted(set(receipt) | set(expected)):
        need(
            key in receipt
            and key in expected
            and json.dumps(receipt[key], sort_keys=True) == json.dumps(expected[key], sort_keys=True),
            f"{path}: unexpected {key}",
        )


def declarations(data, module, lean):
    text = data.decode("utf-8").replace("\r\n", "\n")
    thm = "theorem" if lean else "(?:Theorem|Lemma)"
    obj = "(?:abbrev|def|structure|inductive)" if lean else "(?:Definition|Record|Inductive|Fixpoint)"
    names = re.findall(rf"^{thm} (\w+)", text, re.M)
    defs = re.findall(rf"^{obj} (\w+)", text, re.M)
    audit = r"#print axioms (\w+\.\w+)" if lean else r"Print Assumptions (\w+\.\w+)\."
    queries = re.findall(rf"^{audit}$", text, re.M)
    need(queries == [f"{module}.{name}" for name in names], f"{module}: missing or reordered audit")
    need(len(set(names + defs)) == len(names + defs), f"{module}: duplicate declaration")
    return names, defs


def inventory(folder, modules, counts):
    lean, coq, defs, digests = {}, {}, {}, {}
    for name in modules:
        for ext, target in (("lean", lean), ("v", coq)):
            filename = f"{name}.{ext}"
            data = (folder / filename).read_bytes()
            digests[filename] = sha256(data).hexdigest()
            target[name], items = declarations(data, name, ext == "lean")
            need(sorted(defs.setdefault(name, items)) == sorted(items), f"{name}: different definitions")
        if folder.name != "rank16":
            need(lean[name] == coq[name], f"{name}: different theorem inventory")
    totals = tuple(sum(map(len, system.values())) for system in (lean, coq, defs))
    need(totals == counts, f"{folder.name}: expected {counts}, found {totals}")
    expected = dict(
        sha256=digests,
        lean_trust=0,
        global_axioms=[],
        coqchk="PASS",
        coq_version=["The Coq Proof Assistant, version 8.16.1", "compiled with OCaml 4.13.1"],
    )
    if len(modules) == 1 and folder.name != "scan":
        expected.update(theorems_per_system=lean[modules[0]], reimported_definitions=defs[modules[0]])
    elif folder.name == "rank16":
        # ScaleSharp proves the scalar inequality. The analytic routing
        # argument in the paper is outside these arithmetic modules.
        expected.update(lean_theorems=lean, coq_theorems=coq, reimported_definitions=defs)
    else:
        audit = [f"{m}.{x}" for m in modules for x in lean[m] + defs[m]]
        expected.update(theorems_per_kernel=totals[0], definitions_per_kernel=totals[2], declarations=audit)
    return expected


def manifest(paths):
    root = ROOT.parent
    hashes = {}
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        need(name not in hashes, f"duplicate manifest entry {name}")
        hashes[name] = digest
    for path in paths:
        rel = path.relative_to(root).as_posix()
        need(
            path.is_file()
            and not path.is_symlink()
            and path.resolve().is_relative_to(root)
            and hashes.get(rel) == sha256(path.read_bytes()).hexdigest(),
            f"missing or changed in manifest: {rel}",
        )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--manifest", action="store_true")
    cli.add_argument("--lean", help="Rebuild with this Lean 4.36.0 executable and Coq 8.16.1")
    cli.add_argument("--coq-image", help="Existing local Coq image, run offline by each runner")
    cli.add_argument("--scratch", type=Path)
    args = cli.parse_args()
    if (args.coq_image or args.scratch) and not args.lean:
        cli.error("--coq-image and --scratch require --lean")
    paths = [Path(__file__).resolve(), ROOT.parent / ".github/workflows/verify.yml"]
    paths.extend(ROOT / "row-audit" / name for name in ("check.py", "results.json", "README.md"))
    paths.extend(ROOT / "scan" / name for name in ("oracle.py", "oracle.json", "scan.py", "queries.json"))
    paths.extend(ROOT / "stop-controls" / name for name in ("check.py", "results.json", "README.md"))
    jobs = []
    for group, option, record, modules, counts in GROUPS:
        folder = ROOT / group
        expected = inventory(folder, modules, counts)
        compare(folder / record, expected)
        paths.extend([folder / "run.py", folder / record])
        paths.extend(folder / name for name in expected["sha256"])
        jobs.append((folder, option, expected))
        print(f"PASS {group}: archived Lean/Coq theorems {counts[0]}/{counts[1]}, definitions {counts[2]}", flush=True)
    if args.manifest:
        manifest(paths)
    if not args.lean:
        print("PASS archived records only. No proof kernel was run.")
        return
    with tempfile.TemporaryDirectory(dir=args.scratch) as stage:
        work = Path(stage).resolve()
        for folder, option, expected in jobs:
            output = work / (folder.name + ".json")
            cmd = [
                sys.executable,
                "-I",
                "-B",
                str(folder / "run.py"),
                "--lean",
                args.lean,
                "--scratch",
                str(work),
                "--report",
                str(output),
            ]
            if option:
                cmd.append(option)
            if args.coq_image:
                cmd.extend(["--coq-image", args.coq_image])
            subprocess.run(cmd, check=True)
            compare(output, expected)
    if args.manifest:
        manifest(paths)
    print(f"PASS all {len(jobs)} fresh Lean and Coq replays, imports and coqchk")


if __name__ == "__main__":
    main()
