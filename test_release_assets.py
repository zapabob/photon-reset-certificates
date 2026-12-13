"""Exercise packaging and verification against a synthetic checkout only."""

from hashlib import sha256
import importlib.util
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import warnings
from zipfile import ZIP_STORED, ZipFile


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "verify_release", HERE / "verify_release.py"
)
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
release = verifier.release


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.source = Path(work.name) / "checkout"
        self.assets = Path(work.name) / "downloads"
        self.tex = ("main.tex", "piercing.png", "reset_floor.png", "engram_hc.png")
        self.inputs = {
            f"paper/{name}": name.encode("ascii") + b"\x00\xff\n"
            for name in (*self.tex, "Minimum_Reset_Certificates.pdf")
        }
        self.inputs["proofs/example.lean"] = b"example : 1 = 1 := rfl\n"
        for name, data in self.inputs.items():
            path = self.source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        (self.source / "unlisted").write_bytes(b"excluded")
        self.manifest = self.source / "SHA256SUMS"
        self.manifest.write_bytes(self.digests(self.inputs))

    @staticmethod
    def digests(files):
        return b"".join(
            sha256(data).hexdigest().encode("ascii") + b"  " + name.encode() + b"\n"
            for name, data in sorted(files.items())
        )

    def contents(self, path):
        return {p.name: p.read_bytes() for p in path.iterdir()}

    def update_sums(self):
        assets = self.contents(self.assets)
        del assets["SHA256SUMS.txt"]
        (self.assets / "SHA256SUMS.txt").write_bytes(self.digests(assets))

    def test_reproducible_cli_and_inventory(self):
        for script in ("release_assets.py", "verify_release.py"):
            shutil.copyfile(HERE / script, self.source / script)
            subprocess.run(
                [sys.executable, "-I", "-B", self.source / script, self.assets],
                check=True,
                capture_output=True,
            )
        second = self.assets.with_name("empty")
        second.mkdir()
        release.build(self.source, second)
        outputs = self.contents(self.assets)
        self.assertEqual(outputs, self.contents(second))
        self.assertEqual(
            set(outputs),
            {
                "Minimum_Reset_Certificates.pdf",
                "Minimum_Reset_TeX.zip",
                "Minimum_Reset_Evidence.zip",
                "SHA256SUMS.txt",
            },
        )
        sums = outputs.pop("SHA256SUMS.txt")
        self.assertEqual(sums, self.digests(outputs))
        self.assertEqual(outputs[release.PDF], self.inputs["paper/" + release.PDF])
        members = {
            release.EVIDENCE: {**self.inputs, "SHA256SUMS": self.manifest.read_bytes()},
            release.TEX: {name: self.inputs["paper/" + name] for name in self.tex},
        }
        for name, files in members.items():
            with ZipFile(self.assets / name) as z:
                self.assertEqual(z.namelist(), sorted(files))
                for entry in z.infolist():
                    self.assertEqual(entry.date_time, (1980, 1, 1, 0, 0, 0))
                    self.assertEqual(entry.compress_type, ZIP_STORED)
                    self.assertEqual(entry.external_attr >> 16, 0o100644)
                    self.assertEqual(z.read(entry), files[entry.filename])

    def test_never_overwrite(self):
        release.build(self.source, self.assets)
        before = self.contents(self.assets)
        with self.assertRaises(ValueError):
            release.build(self.source, self.assets)
        self.assertEqual(self.contents(self.assets), before)

    def test_redirected_directory(self):
        # Simulate a junction even on machines without link creation privileges.
        real_resolve = Path.resolve
        proof_dir = self.source.resolve() / "proofs"

        def redirected(path, *args, **kwargs):
            if path == proof_dir:
                return proof_dir.parent.parent / "outside"
            return real_resolve(path, *args, **kwargs)

        with patch.object(Path, "resolve", redirected):
            with self.assertRaisesRegex(ValueError, "Redirected"):
                release.build(self.source, self.assets)
        self.assertFalse(self.assets.exists())

    def test_resealed_metadata(self):
        release.build(self.source, self.assets)
        path = self.assets / release.TEX
        with ZipFile(path, "a") as z:
            z.comment = b"changed"
        self.update_sums()
        with self.assertRaisesRegex(ValueError, "ZIP"):
            verifier.verify(self.source, self.assets)

    def test_manifest_names_and_duplicates(self):
        original = self.manifest.read_bytes()
        outside = self.source.parent / "outside"
        outside.write_bytes(b"abc")
        for name in (
            "../outside",
            outside.as_posix(),
            "/root",
            "C:/outside",
            r"..\outside",
            "file:stream",
            ".git/config",
            "paper/./main.tex",
            "paper//main.tex",
            "paper/../unlisted",
            "nul.txt",
            "proofs/",
            "paper/main.tex.",
            "paper/main.tex",
            "PAPER/Main.tex",
            "SHA256SUMS",
        ):
            with self.subTest(name=name):
                self.manifest.write_bytes(original + self.digests({name: b"abc"}))
                with self.assertRaisesRegex(ValueError, "Unsafe|Duplicate"):
                    release.build(self.source, self.assets)
                self.assertFalse(self.assets.exists())

    def test_wrong_or_incomplete_manifest(self):
        original = self.manifest.read_bytes()
        missing = {k: v for k, v in self.inputs.items() if k != "paper/engram_hc.png"}
        for content in (b"invalid\n", b"", self.digests(missing), original + b"\n"):
            with self.subTest(length=len(content)):
                self.manifest.write_bytes(content)
                with self.assertRaises(ValueError):
                    release.build(self.source, self.assets)
                self.assertFalse(self.assets.exists())
        self.manifest.write_bytes(original)
        release.build(self.source, self.assets)
        (self.source / "paper/main.tex").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "Digest mismatch"):
            release.build(self.source, self.assets.with_name("new"))
        with self.assertRaisesRegex(ValueError, "Digest mismatch"):
            verifier.verify(self.source, self.assets)

    def test_missing_extra_or_altered_asset(self):
        release.build(self.source, self.assets)
        extra = self.assets / "unexpected"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "Unexpected"):
            verifier.verify(self.source, self.assets)
        extra.unlink()
        pdf = self.assets / release.PDF
        pdf.unlink()
        with self.assertRaisesRegex(ValueError, "Unexpected"):
            verifier.verify(self.source, self.assets)
        pdf.write_bytes(b"replacement")
        with self.assertRaisesRegex(ValueError, "External digest"):
            verifier.verify(self.source, self.assets)
        self.update_sums()
        with self.assertRaisesRegex(ValueError, "PDF mismatch"):
            verifier.verify(self.source, self.assets)

    def test_resealed_archives(self):
        release.build(self.source, self.assets)
        for archive, member in [
            (release.TEX, "main.tex"),
            (release.EVIDENCE, "SHA256SUMS"),
        ]:
            path = self.assets / archive
            original = path.read_bytes()
            with ZipFile(path) as z:
                files = {n: z.read(n) for n in z.namelist()}
            for extra in (member, "../outside", "unlisted"):
                with self.subTest(archive=archive, extra=extra):
                    path.write_bytes(original)
                    with warnings.catch_warnings(), ZipFile(path, "a") as z:
                        warnings.filterwarnings("ignore", "Duplicate name")
                        z.writestr(extra, files[member])
                    self.update_sums()
                    with self.assertRaisesRegex(ValueError, "ZIP"):
                        verifier.verify(self.source, self.assets)
            removed = dict(files)
            del removed[member]
            for data in (removed, {**files, member: b"wrong"}):
                path.write_bytes(release.archive(data))
                self.update_sums()
                with self.assertRaisesRegex(ValueError, "ZIP"):
                    verifier.verify(self.source, self.assets)
            path.write_bytes(original)
            self.update_sums()
        self.assertFalse((self.assets.parent / "outside").exists())
        self.assertEqual(
            verifier.verify(self.source, self.assets), 1 + len(self.inputs)
        )


if __name__ == "__main__":
    unittest.main()
