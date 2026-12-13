"""Check the ranked-mass and scalar lemmas in Lean 4.36.0 and Coq 8.16.1."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
COMMON = {
    "Rank16": [
        "shiftBound", "splitMass", "lastLower", "scaleBounds", "rescale",
        "correctedLarger", "orderedScale", "rank16Gap", "lastIncrement",
        "positiveCoordinate", "lastBounds", "flatMass", "equalRanks",
        "oppositeExample",
    ],
    "ScaleSharp": [
        "squareSum", "orderedGap", "squareGap", "baseIdentity", "scaledSquare",
        "regroup", "correctedIdentity", "bounds", "attained",
    ],
    "Extrema": [
        "equalParts", "sumRigidity", "constantPrefix", "flatFromEnds",
        "flatFromLast", "flatFromRatio", "upperEquality", "massZero",
        "lowerScale", "zeroCoefficient",
    ],
}
LEAN = {
    "Rank16": COMMON["Rank16"][:4] + ["mulAssoc"] + COMMON["Rank16"][4:],
    "ScaleSharp": ["addMul", "mulLeftComm", "gapDistance"] + COMMON["ScaleSharp"],
    "Extrema": COMMON["Extrema"],
}
DEFINITIONS = {
    "Rank16": ["mass", "Ranked", "LEq", "Eqv", "Less", "coordinate", "uniform",
               "leftScore", "rightScore"],
    "ScaleSharp": ["gap"],
    "Extrema": ["Flat"],
}


def run(tmp, *args):
    proc = subprocess.run(args, cwd=tmp, env=dict(os.environ, LEAN_PATH=str(tmp)),
                          encoding="utf-8", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def stage(tmp):
    hashes = {}
    for module in COMMON:
        for suffix, expected, theorem, audit, definition in [
                (".lean", LEAN[module], r"theorem", rf"#print axioms {module}\.(\w+)", "def"),
                (".v", COMMON[module], r"(?:Theorem|Lemma)",
                 rf"Print Assumptions {module}\.(\w+)\.", r"(?:Fixpoint|Definition)")]:
            name = module + suffix
            target = tmp / name
            shutil.copyfile(ROOT / name, target)
            source = target.read_text(encoding="utf-8")
            if (re.findall(rf"^{theorem} (\w+) ", source, re.M) != expected
                    or re.findall(rf"^{audit}$", source, re.M) != expected
                    or re.findall(rf"^{definition} (\w+) ", source, re.M) != DEFINITIONS[module]):
                raise RuntimeError("Unexpected declaration or audit inventory in " + name)
            hashes[name] = sha256(target.read_bytes()).hexdigest()
    return hashes


def check_lean(tmp, lean):
    version = run(tmp, lean, "--version").strip()
    if "version 4.36.0," not in version:
        raise RuntimeError("Expected Lean 4.36.0")
    flags = [lean, "-j1", "-t", "0", "-DwarningAsError=true"]
    imports = [f"import {module}" for module in COMMON]
    expected = []
    for module, names in LEAN.items():
        out = run(tmp, *flags, "-o", module + ".olean", module + ".lean")
        full = [f"{module}.{n}" for n in names + DEFINITIONS[module]]
        lines = [f"'{n}' does not depend on any axioms" for n in full]
        if out.splitlines() != lines[:len(names)]:
            raise RuntimeError("Unexpected Lean source report for " + module)
        imports.extend(f"#print axioms {n}" for n in full)
        expected.extend(lines)
    (tmp / "Recheck.lean").write_text("\n".join(imports) + "\n", encoding="utf-8")
    if run(tmp, *flags, "Recheck.lean").splitlines() != expected:
        raise RuntimeError("Unexpected Lean import report")
    return version


def check_coq(tmp, image):
    imports = [f"Require {m}." for m in COMMON]
    imports.extend(f"Print Assumptions {m}.{m}.{n}." for m in COMMON
                   for n in COMMON[m] + DEFINITIONS[m])
    (tmp / "Recheck.v").write_text("\n".join(imports) + "\n", encoding="utf-8")
    modules = [*COMMON, "Recheck"]
    commands = ["coqc --version", *(f"coqc -q {m}.v" for m in modules),
                "coqchk -silent -o " + " ".join(modules)]
    if image:
        out = run(tmp, "docker", "run", "--rm", "--pull=never", "--network=none",
                  "--cpus=1", "--memory=512m", "--mount",
                  f"type=bind,source={tmp},target=/src,readonly", "-w", "/work",
                  image, "sh", "-ec", "cp /src/*.v . && " + " && ".join(commands))
    else:
        out = "".join(run(tmp, *cmd.split()) for cmd in commands)
    report, mark, summary = out.partition("CONTEXT SUMMARY")
    closed = sum(2 * len(COMMON[m]) + len(DEFINITIONS[m]) for m in COMMON)
    lines = report.strip().splitlines()
    if (not mark or "version 8.16.1\n" not in report
            or lines[2:] != ["Closed under the global context"] * closed):
        raise RuntimeError("Unexpected Coq version or assumption report")
    for entry in ["Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"]:
        if f"* {entry}: <none>" not in summary.splitlines():
            raise RuntimeError("Unexpected coqchk context for " + entry)
    return lines[:2]


def check(tmp, lean, image):
    hashes = stage(tmp)
    lean_version = check_lean(tmp, lean)
    coq_version = check_coq(tmp, image)
    for name, digest in hashes.items():
        if sha256((tmp / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError("Source changed during check for " + name)
    for module in COMMON:
        print(f"PASS  {module}  Lean {len(LEAN[module])}, Coq {len(COMMON[module])}")
    print("PASS  re-imported theorems and definitions, coqchk")
    return {"sha256": hashes, "lean_version": lean_version, "lean_trust": 0,
            "coq_version": coq_version, "coqchk": "PASS",
            "lean_theorems": LEAN, "coq_theorems": COMMON,
            "reimported_definitions": DEFINITIONS, "global_axioms": []}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--coq-image")
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--report", type=Path, help="Write a fresh JSON receipt on success")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as path:
        receipt = check(Path(path).resolve(), args.lean, args.coq_image)
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as output:
            json.dump(receipt, output, indent=2, sort_keys=True)
            output.write("\n")
