"""Reconstruct the independent audit's three SHA-256 input streams in memory."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product

# RESULTS.json, enumeration.counts.input_hashes. No external files are needed.
EXPECTED = {
    "rows": "27deca59ee95c6787dd37f9b4db421e4b05bfd044aa9aecf7a972425b054140d",
    "S8": "d44d0a48d29a3c91c4e4e284fa37bd642f75a5d7b087cc292f255fbee50fb683",
    "S16": "309ff9fe3d828c522884627e17e71e65c04ce73f81e07c40c8e02e4951c40a0e",
}


def main():
    streams = {name: sha256() for name in EXPECTED}
    multiplicities = Counter()
    checks = Counter()
    inputs = tuple(product(range(1, 18), range(-2, 3), range(-2, 3)))
    for ascending in combinations_with_replacement(range(1, 5), 16):
        p = ascending[::-1]
        q = p[-1]
        multiplicities[q] += 1
        row = ",".join(map(str, p))
        streams["rows"].update(f"{row}\n".encode("ascii"))
        for k in (8, 16):
            tag = f"S{k}"
            prefix = f"{row}|{tag}|{sum(p[:k])}|"
            stream = "".join(f"{prefix}{g}|{x}|{y}\n" for g, x, y in inputs)
            streams[tag].update(stream.encode("ascii"))
        # Both denominators are positive. Evaluate the numerator sign once.
        for g, x, y in inputs:
            gap = g + q * (x - y)
            checks["assignments"] += 1
            checks["safe"] += g > 4*q
            checks["tie"] += gap == 0
            checks["reversal"] += gap < 0
            if g > 4*q and gap <= 0:
                raise RuntimeError(f"False certificate at {q, g, x, y}")
    actual = {name: h.hexdigest() for name, h in streams.items()}
    if actual != EXPECTED:
        raise RuntimeError(f"Unexpected input streams {actual}")
    if multiplicities != {1: 816, 2: 136, 3: 16, 4: 1}:
        raise RuntimeError(f"Unexpected rank-sixteen counts {multiplicities}")
    if checks != {"assignments": 411825, "safe": 297825, "tie": 9690, "reversal": 13110}:
        raise RuntimeError(f"Unexpected per-denominator counts {checks}")
    for name, digest in actual.items():
        print(name, digest)
    print("PASS", multiplicities.total(), "rows, per denominator", dict(checks))


if __name__ == "__main__":
    main()
