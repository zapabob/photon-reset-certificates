"""Recheck Route16 in Lean 4.36.0 and Coq 8.16.1, offline."""
import argparse
import ctypes
import shutil
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
NAMES = (
    "regroup addMul deletionBound seedBound pair inflate allPairs subtotalBound maxDrift "
    "bitMono sizeMono noLastLoss equalMask selected slotStable movesBound stageFixed "
    "prefixBound allRoutes throughOutput finalOrder greedyToken equalityTie staleRadiusFlip "
    "uniformGap downstreamFlip dispatchFlip"
).split()
DEFS = (
    "Moves Gap Ahead WeakTop bit size subtotal TopSum Same NoCross Stage err Valid Guard "
    "Fixed Trace radius Conditions first16 firstScores topTwo dispatch leftTerm rightTerm afterMute"
).split()


def floor():
    if os.name == "nt":
        data = (ctypes.c_ulonglong * 8)()
        data[0] = 64
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(data)):
            raise RuntimeError("memory query failed")
        if data[2] <= 4608 * (1 << 20) or shutil.disk_usage("C:/").free <= 5600 * (1 << 20):
            raise SystemExit("Deferred. Need >4608 MiB available RAM and >5600 MiB free on C.")


def run(folder, *args):
    floor()
    env = dict(os.environ, LEAN_PATH=str(folder), TMP=str(folder), TEMP=str(folder),
               TMPDIR=str(folder))
    result = subprocess.run(args, cwd=folder, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    floor()
    return result.stdout


def stage(folder):
    hashes = {}
    for name, theorem, definition, query in [
        ("Route16.lean", "theorem", "(?:def|structure)", r"#print axioms Route16\.(\w+)"),
        ("Route16.v", "Theorem", "(?:Definition|Fixpoint|Record)",
         r"Print Assumptions Route16\.(\w+)\."),
    ]:
        source = (ROOT / name).read_bytes()
        text = source.decode("utf-8").replace("\r\n", "\n")
        if (re.findall(rf"^{theorem} (\w+) ", text, re.M) != NAMES
                or re.findall(rf"^{definition} (\w+) ", text, re.M) != DEFS
                or re.findall(rf"^{query}$", text, re.M) != NAMES):
            raise RuntimeError("Unexpected declarations or audit in " + name)
        hashes[name] = sha256(source).hexdigest()
        (folder / name).write_bytes(source)
    return hashes


def lean_check(folder, lean):
    version = run(folder, lean, "--version").strip()
    if "version 4.36.0," not in version:
        raise RuntimeError("Lean 4.36.0 required")
    flags = [lean, "-j1", "-t", "0", "-DwarningAsError=true"]
    report = run(folder, *flags, "-o", "Route16.olean", "Route16.lean")
    expected = [f"'Route16.{t}' does not depend on any axioms" for t in NAMES + DEFS]
    if report.splitlines() != expected[:len(NAMES)]:
        raise RuntimeError("Unexpected Lean axiom report")
    queries = "".join(f"#print axioms Route16.{t}\n" for t in NAMES + DEFS)
    (folder / "Recheck.lean").write_text("import Route16\n" + queries, encoding="utf-8")
    if run(folder, *flags, "Recheck.lean").splitlines() != expected:
        raise RuntimeError("Unexpected Lean import report")
    return version


def coq_check(folder, image):
    queries = "".join(f"Print Assumptions Route16.Route16.{t}.\n" for t in NAMES + DEFS)
    (folder / "Recheck.v").write_text("Require Route16.\n" + queries, encoding="utf-8")
    commands = ["coqc --version", "coqc -q Route16.v", "coqc -q Recheck.v",
                "coqchk -silent -o Route16 Recheck"]
    if image:
        out = run(folder, "docker", "run", "--rm", "--pull=never", "--network=none",
                  "--cpus=1", "--memory=512m", "--mount",
                  f"type=bind,source={folder},target=/src,readonly", "-w", "/work",
                  image, "sh", "-ec", "cp /src/*.v . && " + " && ".join(commands))
    else:
        out = "".join(run(folder, *cmd.split()) for cmd in commands)
    report, marker, summary = out.partition("CONTEXT SUMMARY")
    lines = report.strip().splitlines()
    expected = ["Closed under the global context"] * (2 * len(NAMES) + len(DEFS))
    if not marker or "version 8.16.1\n" not in report or lines[2:] != expected:
        raise RuntimeError("Unexpected Coq version or assumption report")
    for field in ("Axioms", "Constants/Inductives relying on type-in-type",
                  "Constants/Inductives relying on unsafe (co)fixpoints",
                  "Inductives whose positivity is assumed"):
        if f"* {field}: <none>" not in summary.splitlines():
            raise RuntimeError("Unexpected coqchk context for " + field)
    return lines[:2]


def check(folder, lean, image):
    hashes = stage(folder)
    lv = lean_check(folder, lean)
    cv = coq_check(folder, image)
    for name, digest in hashes.items():
        if any(sha256((p / name).read_bytes()).hexdigest() != digest for p in (ROOT, folder)):
            raise RuntimeError("Source changed during check for " + name)
    print(f"PASS Lean and Coq, {len(NAMES)} theorems and {len(DEFS)} definitions per system,"
          " fresh imports and coqchk.")
    return {"sha256": hashes, "lean_version": lv, "lean_trust": 0, "coq_version": cv,
            "coqchk": "PASS", "theorems_per_system": NAMES, "reimported_definitions": DEFS,
            "global_axioms": []}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--coq-image")
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--report", type=Path, help="Write a new JSON receipt on success")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
        receipt = check(Path(directory).resolve(), args.lean, args.coq_image)
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as output:
            json.dump(receipt, output, indent=2, sort_keys=True)
            output.write("\n")
