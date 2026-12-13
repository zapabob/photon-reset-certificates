"""Synthetic exact row checks, with in-memory files and no model access."""

from hashlib import sha256
import importlib.util
from io import BytesIO
import json
from pathlib import Path
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location("check_rows", Path(__file__).with_name("check_rows.py"))
c = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(c)
ONE = 1 << 133
FILES = {
    # Reference 1.5, Q8_0 1.5, IQ4_NL 1.
    2: {
        "BF16": b"\xc0\x3f" * 128,
        "Q8_0": (b"\x00\x38" + b"\x03" * 32) * 4,
        "IQ4_NL": (b"\x00\x3c" + b"\x88" * 16) * 4,
    },
    # Reference 1, Q8_0 0, IQ4_NL 1.
    7: {"BF16": b"\x80\x3f" * 128, "Q8_0": bytes(136), "IQ4_NL": (b"\x00\x3c" + b"\x88" * 16) * 4},
    # Reference 2^-133, both approximations 0.
    8: {"BF16": b"\x01\x00" * 128, "Q8_0": bytes(136), "IQ4_NL": bytes(72)},
}
SMALL = f"1/{1 << 259}"
EXPECTED = {
    2: {"BF16": "288", "Q8_0": "0", "IQ4_NL": "32"},
    7: {"BF16": "128", "Q8_0": "128", "IQ4_NL": "0"},
    8: {kind: SMALL for kind in FILES[8]},
}
DRAWS = [2, 7, 8] + [2] * 7 + [8] * 22


def read(path, mode):
    if mode != "rb" or path.suffix != ".bin":
        raise AssertionError("unexpected file operation")
    return BytesIO(FILES[int(path.stem)][path.parent.name])


def sample():
    rows = [
        dict(id=i, sha256={k: sha256(b).hexdigest() for k, b in FILES[i].items()}, sse=EXPECTED[i].copy())
        for i in DRAWS
    ]
    return dict(rows=rows, q8_better=8, iq4_better=1, ties=23, p_two_sided="5/128")


class CheckRows(unittest.TestCase):
    def test_read_only_cli(self):
        files = {c.DRAWS: json.dumps(DRAWS).encode(), Path("result.json"): json.dumps(sample()).encode()}
        with (
            patch("sys.argv", ["check_rows.py", "--cache", "cache", "--results", "result.json"]),
            patch.object(Path, "read_bytes", autospec=True, side_effect=files.__getitem__),
            patch.object(Path, "open", autospec=True, side_effect=read),
            patch("builtins.print") as output,
        ):
            c.main()
        status, summary = output.call_args.args
        self.assertEqual(status, "PASS 32 draws")
        self.assertEqual(json.loads(summary), dict(q8_better=8, iq4_better=1, ties=23, p_two_sided="5/128"))

    def test_signed_boundary_values(self):
        words = (0, 0x8000, 1, 0x807F, 0x0080, 0xBF80, 0x7F7F, 0xFF7F)
        raw = b"".join(w.to_bytes(2, "little") for w in words) * 16
        self.assertEqual(c.decode("BF16", raw), [0, 0, 1, -127, 128, -ONE, 255 << 253, -(255 << 253)] * 16)
        codes = bytes((128, 255, 0, 127)) * 8
        for scale, value in ((0x8000, 0), (1, 1 << 109), (0xBC00, -ONE), (0x7BFF, 65504 * ONE)):
            self.assertEqual(
                c.decode("Q8_0", (scale.to_bytes(2, "little") + codes) * 4),
                [x * value for x in (-128, -1, 0, 127)] * 32,
            )

    def test_halves_and_independent_block_scales(self):
        lut = [-127, -104, -83, -65, -49, -35, -22, -10, 1, 13, 25, 38, 53, 69, 89, 113]
        codes = bytes((15 - j) * 16 + j for j in range(16))
        data = b"".join(s.to_bytes(2, "little") + codes for s in (0x3C00, 0xBC00, 0x4000, 1))
        expected = [x * s for s in (ONE, -ONE, 2 * ONE, 1 << 109) for x in lut + lut[::-1]]
        self.assertEqual(c.decode("IQ4_NL", data), expected)

    def test_bad_elements_and_lengths(self):
        for kind, size in c.SIZES.items():
            for length in (size - 1, size + 1):
                with self.assertRaises(ValueError):
                    c.decode(kind, bytes(length))
            for bits in (0xFF80, 0x7FC0) if kind == "BF16" else (0xFC00, 0x7E00):
                with self.assertRaises(ValueError):
                    c.decode(kind, bits.to_bytes(2, "little") + bytes(size - 2))

    def test_sign_tail(self):
        self.assertEqual(c.sign_p(0, 0), "1")
        self.assertEqual(c.sign_p(15, 15), "1")
        self.assertEqual(c.sign_p(1, 8), "5/128")
        self.assertEqual(c.sign_p(32, 0), "1/2147483648")

    @patch.object(Path, "open", autospec=True, side_effect=read)
    def test_with_replacement(self, opened):
        self.assertEqual(c.verify(Path("cache"), DRAWS, sample())["p_two_sided"], "5/128")
        self.assertEqual(opened.call_count, 9)
        all_ties = dict(rows=[sample()["rows"][2]] * 32, q8_better=0, iq4_better=0, ties=32, p_two_sided="1")
        self.assertEqual(c.verify(Path("cache"), [8] * 32, all_ties)["ties"], 32)

    def test_refuse_ambiguous_json_and_drift(self):
        with self.assertRaises(ValueError):
            json.loads('{"id": 8, "id": 2}', object_pairs_hook=c.unique_keys)
        with patch.object(Path, "open", autospec=True, side_effect=read):
            for draws in (DRAWS[1:], [True] + DRAWS[1:], list(reversed(DRAWS))):
                with self.assertRaises(ValueError):
                    c.verify(Path("cache"), draws, sample())
            for key, value in (("ties", 22), ("iq4_better", True), ("q8_better", 7), ("p_two_sided", "1/128")):
                with self.assertRaises(ValueError):
                    c.verify(Path("cache"), DRAWS, {**sample(), key: value})
            for key in ("sha256", "sse"):
                for kind in c.SIZES:
                    result = sample()
                    result["rows"][-1][key][kind] = "incorrect"
                    with self.assertRaises(ValueError):
                        c.verify(Path("cache"), DRAWS, result)


if __name__ == "__main__":
    unittest.main()
