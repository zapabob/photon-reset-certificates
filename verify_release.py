"""Verify the four release files against this checkout without extracting ZIPs."""

import argparse
from hashlib import sha256
import importlib.util
from io import BytesIO
from pathlib import Path
from zipfile import BadZipFile, ZipFile


ROOT = Path(__file__).resolve().parent
# Python -I deliberately excludes the script directory from the import path.
spec = importlib.util.spec_from_file_location(
    "release_assets", ROOT / "release_assets.py"
)
release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(release)


def check_zip(name, payload, expected):
    # Require the canonical bytes before reading any member supplied by a download.
    if payload != release.archive(expected):
        raise ValueError(f"ZIP content or metadata mismatch in {name}")
    with ZipFile(BytesIO(payload)) as z:
        if z.namelist() != sorted(expected):
            raise ValueError(f"Wrong ZIP member list in {name}")
        for path, content in expected.items():
            if z.read(path) != content:
                raise ValueError(f"Wrong content for {path!r} in {name}")


def verify(root, directory):
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError(f"Expected a directory at {directory}")
    directory = directory.resolve(strict=True)
    names = {release.PDF, release.TEX, release.EVIDENCE, release.CHECKSUMS}
    if {p.name for p in directory.iterdir()} != names:
        raise ValueError("Unexpected release contents")
    files = release.snapshot(root)
    assets = {name: release.regular(directory, name).read_bytes() for name in names}
    sums = assets.pop(release.CHECKSUMS)
    expected = "".join(
        sha256(assets[name]).hexdigest() + "  " + name + "\n" for name in sorted(assets)
    ).encode("ascii")
    if sums != expected:
        raise ValueError("External digest mismatch")
    if assets[release.PDF] != files[f"paper/{release.PDF}"]:
        raise ValueError("PDF mismatch")
    tex = {name: files[f"paper/{name}"] for name in release.TEX_FILES}
    check_zip(release.TEX, assets[release.TEX], tex)
    check_zip(release.EVIDENCE, assets[release.EVIDENCE], files)
    return len(files)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    args = cli.parse_args()
    try:
        count = verify(ROOT, args.directory)
    except (BadZipFile, OSError, ValueError) as exc:
        cli.error(str(exc))
    print(
        f"PASS PDF, {len(release.TEX_FILES)} TeX members, {count} evidence members and external digests"
    )


if __name__ == "__main__":
    main()
