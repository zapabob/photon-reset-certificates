"""Run locally with python -I -B test_rows.py. No network or model files needed."""

import importlib.util
from fractions import Fraction
import io
from pathlib import Path
import struct
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "rows", Path(__file__).with_name("rows.py")
)
rows = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rows)


class Range(io.BytesIO):
    status = 206
    headers = {"Content-Range": "bytes 192-447/40960917696"}


class RowChecks(unittest.TestCase):
    def test_ranges(self):
        for status, start, size in [
            (200, 192, 256),
            (206, 193, 256),
            (206, 192, 257),
            (206, 192, 255),
        ]:
            response = Range(bytes(size))
            response.status = status
            response.headers = {
                "Content-Range": f"bytes {start}-{start + 255}/40960917696"
            }
            with (
                patch.object(rows, "urlopen", return_value=response),
                self.assertRaises(ValueError),
            ):
                rows.get_range("BF16", 192, 256)
        with patch.object(rows, "urlopen", return_value=Range(bytes(256))):
            self.assertEqual(rows.get_range("BF16", 192, 256), bytes(256))

    def test_exact_known_row(self):
        bf = struct.pack("<H", 0x3F80) * 128
        q8 = struct.pack("<e", 0.5) + bytes([2] * 32)
        iq4 = struct.pack("<e", 1) + bytes([0x78] * 16)
        blobs = dict(BF16=bf, Q8_0=q8 * 4, IQ4_NL=iq4 * 4)
        self.assertEqual(rows.decode("IQ4_NL", iq4 * 4)[:32], [1] * 16 + [-10] * 16)
        self.assertEqual(
            rows.errors(blobs), {"BF16": 128, "Q8_0": 0, "IQ4_NL": 64 * 121}
        )
        sub = struct.pack("<H", 1) * 128
        self.assertEqual(rows.decode("BF16", sub)[0], Fraction(1, 2**133))
        self.assertEqual(
            rows.decode("Q8_0", (struct.pack("<e", 0.5) + bytes([255] * 32)) * 4)[0],
            Fraction(-1, 2),
        )

    def test_invalid_values_and_wrong_width(self):
        with self.assertRaises((ValueError, OverflowError)):
            rows.decode("BF16", struct.pack("<H", 0x7F80) * 128)
        with self.assertRaises(ValueError):
            rows.decode("IQ4_NL", bytes(71))

    def test_two_sided(self):
        for a, b, p in [
            (0, 0, 1),
            (1, 2, 1),
            (4, 0, Fraction(1, 8)),
            (1, 5, Fraction(7, 32)),
        ]:
            self.assertEqual(rows.sign(a, b), p)
            self.assertEqual(rows.sign(b, a), p)


if __name__ == "__main__":
    unittest.main()
