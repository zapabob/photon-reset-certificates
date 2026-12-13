"""Rebuild the speculative decoding supplements and audit their assumptions offline."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {
    "SpeculativePrefix": (
        "mismatch accepted splitDraft matchedTail correctionAt bonusAt atBoundary consumeLast consumeLength lengthLast pending rowAgreement agreementIff windowGreedy greedyPrefix certifiedPrefix publishedPrefix certifiedEmission scheduleTransfer ignoresFuture causalCounterexample",
        "History Predictor consume greedy window Matches Boundary Agrees afterRows Prefix publish emit Causal liftRow",
    ),
    "PrefixKV": (
        "length split earlier prefixWords restore readSame noninterference pointerOnly",
        "Row Cache Same push write rollback observe scan page decode",
    ),
    "CausalJacobi": (
        "restrict extend common commute fixedAfter stable unique prefixCriterion convergence shiftStrict frontier tight localOnly diagonalCounterexample",
        "Stream Rule Same Strict Fixed iterate shift zeros Masked",
    ),
    "PublishedRows": ("step monotone lower optimum paidZero", "cost Covers Packing"),
}


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def run(work, *args):
    env = dict(os.environ, LEAN_PATH=str(work), TMP=str(work), TEMP=str(work), TMPDIR=str(work))
    p = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", timeout=600)
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout.strip().splitlines()


def check(work, lean, image, with_greedy=False, *, root=ROOT, inventory=MODULES):
    modules = dict(inventory)
    if with_greedy:
        modules["GreedyPacking"] = ("cursorStep cursorBound cursorHit criterion widen covers packingAt packing minimal realize", "due cursor schedule Earlier")
    version = run(work, lean, "--version")[0]
    need("version 4.36.0," in version, version)
    flags = [lean, "-j1", "-t", "0", "-DwarningAsError=true"]
    hashes, audit, coq = {}, [], []
    total = 0
    for name, (theorems, defs) in modules.items():
        ts, ds = theorems.split(), defs.split()
        total += len(ts)
        for ext in ("lean", "v"):
            filename = f"{name}.{ext}"
            source = (root / filename).read_bytes()
            body = source.decode().replace("\r\n", "\n")
            need(re.findall(r"^(?:theorem|Theorem) (\w+)", body, re.M) == ts, "theorems " + filename)
            names = re.findall(r"^(?:abbrev|def|structure|inductive|Definition|Record|Inductive|Fixpoint) (\w+)", body, re.M)
            need(sorted(names) == sorted(ds), "definitions " + filename)
            need(not re.search(r"\b(?:sorry|admit|Admitted|axiom|Axiom|unsafe)\b", body), "unchecked source " + filename)
            (work / filename).write_bytes(source)
            hashes[filename] = sha256(source).hexdigest()
        expected = [f"'{name}.{t}' does not depend on any axioms" for t in ts]
        seen = run(work, *flags, "-o", name + ".olean", name + ".lean")
        need(seen == expected, seen)
        audit.extend(f"{name}.{x}" for x in ts + ds)
        coq.extend(f"Print Assumptions {name}.{name}.{x}." for x in ts + ds)
        print(name, len(ts), len(ds), flush=True)
    imports = "".join(f"import {m}\n" for m in modules)
    (work / "Recheck.lean").write_text(imports + "".join(f"#print axioms {x}\n" for x in audit), encoding="utf8")
    need(run(work, *flags, "Recheck.lean") == [f"'{x}' does not depend on any axioms" for x in audit], "Lean reimport")
    imports = "".join(f"Require {m}.\n" for m in modules)
    (work / "Recheck.v").write_text(imports + "\n".join(coq) + "\n", encoding="utf8")
    names = [*modules, "Recheck"]
    commands = ["coqc --version"] + ["coqc -q " + m + ".v" for m in names] + ["coqchk -silent -o " + " ".join(names)]
    if image:
        lines = run(
            work,
            "docker",
            "run",
            "--rm",
            "--pull=never",
            "--network=none",
            "--cpus=1",
            "--memory=512m",
            "--mount",
            f"type=bind,source={work},target=/src,readonly",
            "-w",
            "/work",
            image,
            "sh",
            "-ec",
            "cp /src/*.v . && " + " && ".join(commands),
        )
    else:
        lines = [s for cmd in commands for s in run(work, *cmd.split())]
    header = lines.index("CONTEXT SUMMARY")
    report = [s for s in lines[:header] if s]
    need("version 8.16.1" in report[0], report[:2])
    need(report[2:] == ["Closed under the global context"] * (total + len(coq)), report[:8])
    for key in ("Axioms", "Constants/Inductives relying on type-in-type", "Constants/Inductives relying on unsafe (co)fixpoints", "Inductives whose positivity is assumed"):
        need(f"* {key}: <none>" in lines[header:], lines[header:])
    for filename, digest in hashes.items():
        for base in (root, work):
            need(sha256((base / filename).read_bytes()).hexdigest() == digest, "changed source " + filename)
    print("PASS", total, "theorems and", len(audit) - total, "definitions per kernel, fresh imports and coqchk")
    return dict(lean_version=version, lean_trust=0, coq_version=report[:2], global_axioms=[], coqchk="PASS", theorems_per_kernel=total, definitions_per_kernel=len(audit) - total, declarations=audit, sha256=hashes)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--coq-image")
    cli.add_argument("--scratch", type=Path)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--with-greedy", action="store_true", help="Also construct the attaining right-endpoint schedule and its packing")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch) as folder:
        result = check(Path(folder).resolve(), args.lean, args.coq_image, args.with_greedy)
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(result, f, indent=2, sort_keys=True)
            f.write("\n")
