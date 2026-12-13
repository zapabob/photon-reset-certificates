"""Read-only replay of 32 paired PLE draws, using integers throughout.

Run python -I -B check_rows.py --cache DIR --results PATH. Keep draws.json
beside this file. Each draw contributes one sign, including repetitions.
This tests row reconstruction error, not end-to-end answer accuracy.
"""

import argparse
from hashlib import sha256
import json
from math import gcd
from pathlib import Path


DRAWS = Path(__file__).with_name("draws.json")
SIZES = {"BF16": 256, "Q8_0": 136, "IQ4_NL": 72}
LUT = (-127, -104, -83, -65, -49, -35, -22, -10, 1, 13, 25, 38, 53, 69, 89, 113)
SQUARE_UNIT = 1 << 266  # All values below are integers in units of 2^-133.


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique_keys(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def ratio(n, d):
    k = gcd(n, d)
    return str(n // k) if k == d else f"{n // k}/{d // k}"


def units(data, offset, *, half):
    """Decode a finite little-endian binary16 scale or bfloat16 value."""
    word = data[offset] | (data[offset + 1] << 8)
    bits = 10 if half else 7
    exp = (word & 0x7FFF) >> bits
    require(exp != 0x7FFF >> bits, "nonfinite element or block scale")
    mant = word & ((1 << bits) - 1)
    if exp:
        mant = ((1 << bits) | mant) << (exp - 1)
    # A binary16 subnormal has step 2^-24. A bfloat16 has step 2^-133.
    if half:
        mant <<= 109
    return -mant if word & 0x8000 else mant


def decode(kind, data):
    require(len(data) == SIZES[kind], f"wrong {kind} row size")
    if kind == "BF16":
        return [units(data, i, half=False) for i in range(0, 256, 2)]
    row = []
    stride = SIZES[kind] // 4
    for offset in range(0, len(data), stride):
        scale = units(data, offset, half=True)
        codes = data[offset + 2 : offset + stride]
        if kind == "Q8_0":
            row.extend(scale * (x if x < 128 else x - 256) for x in codes)
        else:
            # Byte j packs positions j and j+16 in this block.
            for shift in (0, 4):
                row.extend(scale * LUT[(x >> shift) & 15] for x in codes)
    require(len(row) == 128, "incomplete dequantization")
    return row


def row_errors(cache, row_id):
    hashes, vectors = {}, {}
    for kind, size in SIZES.items():
        with (cache / kind / f"{row_id}.bin").open("rb") as src:
            data = src.read(size + 1)
        hashes[kind] = sha256(data).hexdigest()
        vectors[kind] = decode(kind, data)
    ref = vectors["BF16"]
    sums = {"BF16": sum(x * x for x in ref)}
    for kind in ("Q8_0", "IQ4_NL"):
        sums[kind] = sum((x - y) ** 2 for x, y in zip(ref, vectors[kind], strict=True))
    return hashes, sums


def sign_p(q8, iq4):
    """Double the smaller inclusive tail, with exact ties removed."""
    total = 1 << (q8 + iq4)
    ways = [1]
    for _ in range(q8 + iq4):
        ways = [a + b for a, b in zip([0, *ways], [*ways, 0], strict=True)]
    return ratio(min(total, 2 * sum(ways[: min(q8, iq4) + 1])), total)


def verify(cache, draws, results):
    require(
        type(draws) is list and len(draws) == 32 and all(type(i) is int and i >= 0 for i in draws),
        "expected 32 nonnegative integer draws",
    )
    rows = results["rows"]
    require(type(rows) is list and len(rows) == len(draws), "wrong row count")
    q8 = iq4 = 0
    checked = {}
    for index, (row_id, row) in enumerate(zip(draws, rows, strict=True)):
        require(type(row["id"]) is int and row["id"] == row_id, f"draw {index} ID mismatch")
        if row_id not in checked:
            checked[row_id] = row_errors(cache, row_id)
        hashes, sums = checked[row_id]
        require(row["sha256"] == hashes, f"draw {index} digest mismatch")
        require(row["sse"] == {k: ratio(v, SQUARE_UNIT) for k, v in sums.items()}, f"draw {index} SSE mismatch")
        q8 += sums["Q8_0"] < sums["IQ4_NL"]
        iq4 += sums["IQ4_NL"] < sums["Q8_0"]
    summary = dict(q8_better=q8, iq4_better=iq4, ties=len(draws) - q8 - iq4, p_two_sided=sign_p(q8, iq4))
    for key, value in summary.items():
        require(type(results[key]) is type(value) and results[key] == value, f"wrong {key}")
    return summary


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--results", type=Path, required=True)
    args = cli.parse_args()
    draws = json.loads(DRAWS.read_bytes())
    results = json.loads(args.results.read_bytes(), object_pairs_hook=unique_keys)
    print("PASS 32 draws", json.dumps(verify(args.cache, draws, results), sort_keys=True))


if __name__ == "__main__":
    main()
