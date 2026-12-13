"""Replay the published checks without starting a model or contacting a service."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fileset():
    """Restrict manifest membership to the public paths and reject traversal."""
    checked = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        f = ROOT / name
        require(re.fullmatch(r"[0-9a-f]{64}", digest), "malformed checksum")
        require(not f.is_symlink() and f.resolve().is_relative_to(ROOT), name)
        require(name not in checked and f.is_file() and sha(f) == digest, name)
        checked.add(name)
    required = {"rows/ResetRows.v", "rows/Reachable.v",
                "independent/GreedyPiercing.v", "independent/ResetHole.v",
                "foundations/coq/RealIntervalCover.v", "foundations/coq/LibraryAudit.v",
                "foundations/coq/coqc02.log", "foundations/coq/libraryaudit.log",
                "proofs/audit.py", "independent/Replay.v", "independent/Length.v",
                "analysis/deterministic_check.py", "evidence/windows/report.json",
                "strata/public/scores.jsonl", "crosscheck/Crosscheck.lean",
                "piercing_check/PiercingTest.lean", "recgen_control/replication/paired_raw.csv"}
    require(required <= checked, "missing files")
    # Disjoint source trees are built separately. No geometric imports are
    # allowed on any path from the discrete scheduling result.
    for code, logs, count, size in [("proofs", "windows", 180, 21),
                                    ("foundations/lean", "topology-lean", 28, 4),
                                    ("rows", "rows", 8, 2)]:
        record = "evidence/" + logs + "/report.json"
        require(record in checked, record)
        stored = json.loads((ROOT / record).read_bytes())
        require(stored["theorems"] == stored["empty_reports"] == count, "proof count")
        modules = stored["modules"]
        require(len(modules) == size and set(modules) ==
                {f.stem for f in (ROOT / code).glob("*.lean")}, "module inventory")
        graph = {}
        for name, meta in modules.items():
            f = ROOT / code / (name + ".lean")
            require(f.relative_to(ROOT).as_posix() in checked and sha(f) == meta["sha256"], name)
            imports = re.findall(r"^import +([^\s]+)", f.read_text("utf-8"), re.M)
            require(imports == meta["inputs"] and set(imports) <= set(modules), name)
            graph[name] = set(imports)
        if code == "proofs":
            cone = {"PhotonIntervalPiercing"}
            while True:
                prev = cone.copy()
                cone |= set().union(*(graph[n] for n in prev))
                if cone == prev:
                    break
            require(cone == {"PhotonIntervalPiercing", "PhotonRecGenPolicy",
                             "PhotonRecGenSchedule", "PhotonRecGenTrace", "PhotonRecGenRobust",
                             "PhotonRecGenMargin", "PhotonRecGenPeano"}, "unexpected piercing import")
        elif code == "rows":
            require(graph == {"Reachable": set(), "ResetRows": set()}, "unexpected row import")
        else:
            require(graph == {"CutCompletion": {"OrderIntervalCover"},
                              "CompletenessStrength": {"OrderIntervalCover"},
                              "CutRespect": {"OrderIntervalCover", "CutCompletion"},
                              "OrderIntervalCover": set()}, "unexpected topology import")
    print(f"PASS {len(checked)} archived digests and disjoint Lean graphs (21 + 4 + 2)", flush=True)


def run(*args, cwd=ROOT):
    print(">", *map(str, args), flush=True)
    subprocess.run(list(map(str, args)), check=True, cwd=cwd)


def python(path, *args):
    run(sys.executable, "-I", "-S", "-B", ROOT / path, *args)


def coq(tmp):
    for stem, count in [("Replay", 26), ("Length", 15), ("GreedyPiercing", 17),
                        ("ResetHole", 6), ("ResetRows", 4), ("Reachable", 2)]:
        source_dir = "rows" if stem in {"ResetRows", "Reachable"} else "independent"
        src = ROOT / source_dir / (stem + ".v")
        shutil.copyfile(src, tmp / src.name)
        out = subprocess.run(["coqc", "-q", src.name], cwd=tmp, check=True,
                             capture_output=True, text=True)
        require(out.stdout.count("Closed under the global context") == count
                and "Axioms:" not in out.stdout and "Axioms:" not in out.stderr,
                f"unexpected dependencies in {src.name}")
        run("coqchk", "-silent", stem, cwd=tmp)
        print(f"PASS {stem} ({count} closed reports)", flush=True)


    # Real analysis lives in its own source tree and has different dependencies.
    top = tmp / "topology"
    top.mkdir()
    for stem in ("RealIntervalCover", "LibraryAudit"):
        src = ROOT / "foundations/coq" / (stem + ".v")
        shutil.copyfile(src, top / src.name)
        out = subprocess.run(["coqc", "-q", src.name], cwd=top, check=True,
                             capture_output=True, text=True)
        # Compare each assumption report, allowing layout differences only.
        saved = src.with_name("coqc02.log" if stem == "RealIntervalCover" else "libraryaudit.log")
        def reports(s):
            return [" ".join(t.split()) for t in s.split("Axioms:")[1:]]
        got = reports(out.stdout)
        require(len(got) >= 6 and got == reports(saved.read_text(encoding="utf-8")),
                f"changed assumptions: {stem}")
        require("Axioms:" not in out.stderr, f"unexpected diagnostics: {stem}")
        if stem == "RealIntervalCover":
            require(len(got) == 6 and "classic :" in got[-1], "real analysis dependencies")
            run("coqchk", "-silent", stem, cwd=top)
        print(f"PASS {stem} (standard real assumptions retained)", flush=True)


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--lean", metavar="EXE", help="path or name of Lean 4.36.0")
    opts.add_argument("--coq", action="store_true", help="run coqc and coqchk")
    opts.add_argument("--smt", action="store_true", help="run Z3 and cvc5 Python packages")
    opts.add_argument("--quick", action="store_true", help="skip the large Python enumeration")
    args = opts.parse_args()
    fileset()
    python("recgen_control/verify_replication.py")
    python("strata/public/gaps.py")
    python("rows/check_rows.py")
    if not args.quick:
        python("analysis/deterministic_check.py")
    with tempfile.TemporaryDirectory(prefix="reset-replay-") as name:
        tmp = Path(name)
        if args.lean:
            python("proofs/audit.py", tmp / "audit", "--lean", args.lean)
            a = json.loads((tmp / "audit/report.json").read_bytes())
            b = json.loads((ROOT / "evidence/windows/report.json").read_bytes())
            for key in ("theorems", "empty_reports", "modules"):
                require(a[key] == b[key], f"audit mismatch for {key}")
            python("proofs/audit.py", tmp / "top", "--lean", args.lean,
                   "--sources", ROOT / "foundations/lean")
            fresh = json.loads((tmp / "top/report.json").read_bytes())
            saved = json.loads((ROOT / "evidence/topology-lean/report.json").read_bytes())
            for key in ("theorems", "empty_reports", "modules"):
                require(fresh[key] == saved[key], f"topology audit mismatch for {key}")
            python("proofs/audit.py", tmp / "rows", "--lean", args.lean,
                   "--sources", ROOT / "rows")
            rows = json.loads((tmp / "rows/report.json").read_bytes())
            saved = json.loads((ROOT / "evidence/rows/report.json").read_bytes())
            for key in ("theorems", "empty_reports", "modules"):
                require(rows[key] == saved[key], f"row audit mismatch for {key}")
            python("crosscheck/run_crosscheck.py", "--proofs", ROOT / "proofs",
                   "--analysis", ROOT / "analysis", "--lean", args.lean)
            python("piercing_check/run_piercing.py", "--proofs", ROOT / "proofs",
                   "--analysis", ROOT / "analysis", "--lean", args.lean)
        if args.coq:
            coq(tmp)
        if args.smt:
            run(sys.executable, "-I", "-B", ROOT / "independent/check_smt.py", tmp / "smt")
            for f in (ROOT / "evidence/smt03").iterdir():
                require(sha(f) == sha(tmp / "smt" / f.name), f"SMT mismatch: {f.name}")
    print("PASS selected checks")


if __name__ == "__main__":
    main()