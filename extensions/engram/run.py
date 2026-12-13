"""Replay the static-table score lemma and counterexamples in two kernels."""

import argparse
import importlib.util
import json
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parent
INVENTORY = {
    "TableGap": ("compose preserve tableFlip equalityTie", "Within Wins Margin")
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--coq-image")
    cli.add_argument("--scratch", type=Path)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--with-cone", action="store_true", help="Include the causal PLE and four-stream block")
    args = cli.parse_args()
    spec = importlib.util.spec_from_file_location(
        "checks", ROOT.parent / "speculative" / "run.py"
    )
    checks = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checks)
    modules = dict(INVENTORY)
    if args.with_cone:
        modules["PrefixCone"] = (
            "tapSame lookupCausal injectCausal blockCausal nextStrict staleHistory",
            "Four Same Causal tap lookup inject block predict",
        )
    with tempfile.TemporaryDirectory(dir=args.scratch) as folder:
        result = checks.check(
            Path(folder).resolve(),
            args.lean,
            args.coq_image,
            root=ROOT,
            inventory=modules,
        )
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write("\n")


if __name__ == "__main__":
    main()
