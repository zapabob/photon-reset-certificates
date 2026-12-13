"""Rebuild the two independent KV reload proofs in a fresh directory.

python run.py --lean /path/to/lean
python run.py --lean /path/to/lean --coq-image photon-coq:local

The optional image must already exist. It can be built from
independent/coq-build/Dockerfile in this repository.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
COQ = ["coqc --version", "coqc -q KVReload.v", "coqchk -silent KVReload"]


def run(path, *args):
    result = subprocess.run(args, cwd=path, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def check(tmp, lean, image):
    for name in ("KVReload.lean", "KVReload.v"):
        shutil.copyfile(ROOT / name, tmp / name)
    ls = (tmp / "KVReload.lean").read_text(encoding="utf-8")
    cs = (tmp / "KVReload.v").read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+) ", ls, re.M)
    coq_names = re.findall(r"^(?:Lemma|Theorem) (\w+) ", cs, re.M)
    audited = re.findall(r"^Print Assumptions KVReload\.(\w+)\.$", cs, re.M)
    if len(names) != 10 or len(coq_names) != 10 or audited != coq_names:
        raise RuntimeError("Unexpected theorem inventory")
    if "version 4.36.0," not in run(tmp, lean, "--version"):
        raise RuntimeError("Expected Lean 4.36.0")
    results = run(tmp, lean, "-j1", "-DwarningAsError=true", "KVReload.lean")
    expected = [f"'KVReload.{n}' does not depend on any axioms" for n in names]
    if results.splitlines() != expected:
        raise RuntimeError("Unexpected Lean axiom report")
    if image:
        log = run(tmp, "docker", "run", "--rm", "--pull=never", "--network=none",
                  "--cpus=1", "--memory=512m", "--mount",
                  f"type=bind,source={tmp},target=/src,readonly", "-w", "/work",
                  image, "sh", "-ec", "cp /src/KVReload.v . && " + " && ".join(COQ))
    else:
        log = "".join(run(tmp, *cmd.split()) for cmd in COQ)
    if ("version 8.16.1\n" not in log or
            log.splitlines().count("Closed under the global context") != len(coq_names)):
        raise RuntimeError("Expected Coq 8.16.1 and ten closed declarations")
    print("PASS  Lean 10/10, Coq 10/10, coqchk")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--coq-image")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        check(Path(scratch).resolve(), args.lean, args.coq_image)
