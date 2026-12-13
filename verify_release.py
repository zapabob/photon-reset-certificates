"""Verify the three release files against the current archival checkout."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import sys

root = Path(__file__).resolve().parent
assets = Path(sys.argv[1]).resolve()


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_zip(name, members):
    with ZipFile(assets / name) as z:
        check(len(z.infolist()) == len(members) and set(z.namelist()) == set(members), name)
        for key, src in members.items():
            check(z.read(key) == (root / src).read_bytes(), key)


pdf = "Minimum_Reset_Certificates.pdf"
tex = "Minimum_Reset_TeX.zip"
sup = "Minimum_Reset_Evidence.zip"
check({p.name for p in assets.iterdir()} == {pdf, tex, sup, "SHA256SUMS.txt"}, "unexpected release contents")
expected = "".join(sha256((assets / s).read_bytes()).hexdigest() + "  " + s + "\n"
                   for s in sorted([pdf, tex, sup]))
check((assets / "SHA256SUMS.txt").read_bytes() == expected.encode("ascii"), "external digests")
check((root / "paper" / pdf).read_bytes() == (assets / pdf).read_bytes(), "PDF")
check_zip(tex, {s: "paper/" + s for s in ("main.tex", "piercing.png", "reset_floor.png")})
members = {"SHA256SUMS": "SHA256SUMS"}
for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    digest, f = line.split("  ", 1)
    check((root / f).resolve().is_relative_to(root), f)
    check(sha256((root / f).read_bytes()).hexdigest() == digest, f)
    members[f] = f
check_zip(sup, members)
print(f"PASS PDF, TeX, {len(members)} evidence members and external digests")
