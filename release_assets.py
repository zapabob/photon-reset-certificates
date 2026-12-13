"""Build the four release files in a new or empty directory from SHA256SUMS."""

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
from zipfile import ZIP_STORED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parent
PDF = "Minimum_Reset_Certificates.pdf"
TEX = "Minimum_Reset_TeX.zip"
EVIDENCE = "Minimum_Reset_Evidence.zip"
CHECKSUMS = "SHA256SUMS.txt"
MANIFEST = "SHA256SUMS"
TEX_FILES = ("main.tex", "piercing.png", "reset_floor.png", "engram_hc.png")


def regular(root, name):
    """Allow only portable relative names and regular files in the given tree."""
    path = root
    for part in name.split("/"):
        if (
            not part
            or part != part.strip()
            or part.endswith(".")
            or part.casefold() == ".git"
            or re.search(r'[\x00-\x1f\x7f\\:*?"<>|]', part)
            or re.match(r"(con|prn|aux|nul|com[1-9]|lpt[1-9])(\.|$)", part, re.I)
        ):
            raise ValueError(f"Unsafe path {name!r}")
        path /= part
        if path.is_symlink() or path.resolve() != path:
            raise ValueError(f"Redirected path {name!r}")
    if not path.is_file():
        raise ValueError(f"Missing regular file {name!r}")
    return path


def snapshot(root):
    """Validate the manifest and retain exactly the bytes that passed the checks."""
    root = root.resolve(strict=True)
    raw = regular(root, MANIFEST).read_bytes()
    files = {MANIFEST: raw}
    seen = {MANIFEST.casefold()}
    for number, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError(f"Malformed {MANIFEST} line {number}")
        digest, name = match.groups()
        if name.casefold() in seen:
            raise ValueError(f"Duplicate path {name!r}")
        seen.add(name.casefold())
        data = regular(root, name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Digest mismatch for {name!r}")
        files[name] = data
    for name in (PDF, *TEX_FILES):
        if f"paper/{name}" not in files:
            raise ValueError(f"Missing paper/{name} in {MANIFEST}")
    return files


def archive(members):
    """Fix order, timestamp, permissions and platform. Avoid codec differences."""
    stream = BytesIO()
    with ZipFile(stream, "w") as output:
        for name, data in sorted(members.items()):
            info = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            output.writestr(info, data, compress_type=ZIP_STORED)
    return stream.getvalue()


def build(root, destination):
    if destination.is_symlink() or (
        destination.exists()
        and (not destination.is_dir() or any(destination.iterdir()))
    ):
        raise ValueError(f"Expected a new or empty directory at {destination}")
    files = snapshot(root)
    assets = {
        PDF: files[f"paper/{PDF}"],
        TEX: archive({name: files[f"paper/{name}"] for name in TEX_FILES}),
        EVIDENCE: archive(files),
    }
    assets[CHECKSUMS] = "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in sorted(assets.items())
    ).encode("ascii")
    destination.mkdir(parents=True, exist_ok=True)
    for name, data in assets.items():
        with (destination / name).open("xb") as output:
            output.write(data)
    return len(files)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    args = cli.parse_args()
    try:
        count = build(ROOT, args.directory)
    except (OSError, ValueError) as exc:
        cli.error(str(exc))
    print(f"Wrote four assets with {count} evidence members to {args.directory}")


if __name__ == "__main__":
    main()
