"""Rebuild the placement and reuse proofs in a fresh directory.

python run.py --lean /path/to/lean
python run.py --lean /path/to/lean --coq-image photon-coq:local

The optional image must already exist. It can be built from
independent/coq-build/Dockerfile in this repository.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {"Placement": 14, "Reuse": 12}
MARK = "=== Reuse ==="
COQ = ["coqc --version", "coqc -q Placement.v", "coqc -q Reuse.v",
       "coqchk -silent Placement Reuse"]


def run(path, *args, env=None):
    result = subprocess.run(args, cwd=path, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def check_module(tmp, lean, module, count):
    for suffix in (".lean", ".v"):
        name = module + suffix
        source = ROOT.parent / "placement" if module == "Placement" else ROOT
        shutil.copyfile(source / name, tmp / name)
    ls = (tmp / (module + ".lean")).read_text(encoding="utf-8")
    cs = (tmp / (module + ".v")).read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+) ", ls, re.M)
    coq_names = re.findall(r"^(?:Lemma|Theorem) (\w+) ", cs, re.M)
    audited = re.findall(rf"^Print Assumptions {module}\.(\w+)\.$", cs, re.M)
    if len(names) != count or len(coq_names) != count or audited != coq_names:
        raise RuntimeError(f"Unexpected theorem inventory for {module}")
    results = run(tmp, lean, "-j1", "-DwarningAsError=true", "-o", module + ".olean",
                  module + ".lean", env=dict(os.environ, LEAN_PATH=str(tmp)))
    expected = [f"'{module}.{n}' does not depend on any axioms" for n in names]
    if results.splitlines() != expected:
        raise RuntimeError(f"Unexpected Lean axiom report for {module}")


def check(tmp, lean, image):
    if "version 4.36.0," not in run(tmp, lean, "--version"):
        raise RuntimeError("Expected Lean 4.36.0")
    for module, count in MODULES.items():
        check_module(tmp, lean, module, count)
    if image:
        commands = [*COQ[:2], f"echo '{MARK}'", *COQ[2:]]
        log = run(tmp, "docker", "run", "--rm", "--pull=never", "--network=none",
                  "--cpus=1", "--memory=512m", "--mount",
                  f"type=bind,source={tmp},target=/src,readonly", "-w", "/work",
                  image, "sh", "-ec", "cp /src/Placement.v /src/Reuse.v . && "
                  + " && ".join(commands))
        reports = log.split(MARK)
    else:
        reports = ["".join(run(tmp, *cmd.split()) for cmd in group)
                   for group in (COQ[:2], COQ[2:])]
    if len(reports) != 2 or "version 8.16.1\n" not in reports[0]:
        raise RuntimeError("Expected Coq 8.16.1 and both module reports")
    for module, report in zip(MODULES, reports):
        if report.splitlines().count("Closed under the global context") != MODULES[module]:
            raise RuntimeError(f"Unexpected Coq assumptions for {module}")
        print(f"PASS  {module}  Lean and Coq {MODULES[module]}/{MODULES[module]}")
    print("PASS  coqchk")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--coq-image")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        check(Path(scratch).resolve(), args.lean, args.coq_image)
