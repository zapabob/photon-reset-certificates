"""Optimal membership-query scans and finite checks of their hypotheses.

A row t has codes 0 (free), 1,...,t+1 (reset at s has code s+1).
The last code always passes. No membership oracle is called on that code.
"""

from itertools import product
import json
from pathlib import Path
from typing import Callable

Oracle = Callable[[int, int], bool]


def minima(n: int, accepts: Oracle, *, validate: bool = True) -> tuple[int, ...] | None:
    """Return all reachable minima. With validation reject any reachable hole.

    Setting validate=False is sound only under the upward-closure promise.
    The caller must guarantee a safe immediate reset in either case.
    """
    if n < 0:
        raise ValueError("negative number of decisions")
    first = 0
    result = []
    for t in range(n):
        while first <= t and not accepts(t, first):
            first += 1
        if validate and any(not accepts(t, j) for j in range(first + 1, t + 1)):
            return None
        result.append(first)
    return tuple(result)


def schedule(left: tuple[int, ...]) -> tuple[int, ...]:
    last = 0
    paid = []
    for t, code in enumerate(left):
        if not last <= t or not 0 <= code <= t + 1:
            raise ValueError("invalid endpoint")
        if last < code:
            last = t + 1
            paid.append(t)
    return tuple(paid)


def require(ok: bool, witness: object):
    if not ok:
        raise RuntimeError(repr(witness))


def full_reference(rows):
    """Compute actual reachable sets even after a hole."""
    live = {0}
    out = []
    for t, mask in enumerate(rows):
        live = {j for j in live if mask >> j & 1} | {t + 1}
        if len(live) != t + 2 - min(live):
            return None
        out.append(min(live))
    return tuple(out)


def probe(rows, validate):
    queries = set()

    def read(t, j):
        require(0 <= j <= t < len(rows) and (t, j) not in queries, (t, j))
        queries.add((t, j))
        return bool(rows[t] >> j & 1)

    result = minima(len(rows), read, validate=validate)
    return result, queries


def sensitivity(n):
    """One-bit neighboring inputs witnessed at the asserted lower bounds."""
    whole = tuple((1 << (t + 1)) - 1 for t in range(n))
    stair = tuple(1 << t for t in range(n))
    require(full_reference(stair) == tuple(range(n)), n)
    checks = []
    for rows, validate in ((stair, False), (whole, True)):
        base, asked = probe(rows, validate)
        sensitive = set()
        rejected = 0
        for t in range(n):
            for j in range(t + 1):
                other = rows[:t] + (rows[t] ^ (1 << j),) + rows[t + 1 :]
                oracle = full_reference(other)
                if oracle is None:
                    rejected += 1
                if (validate or oracle is not None) and oracle != base:
                    sensitive.add((t, j))
        require(asked == sensitive, (n, validate, asked, sensitive))
        checks.append(len(sensitive))
        if validate:
            require(rejected == n * (n - 1) // 2, (n, rejected))
    return checks


def sweep(n):
    naive = valid = peak_fast = peak_full = 0
    for rows in product(*(range(1 << (t + 1)) for t in range(n))):
        naive += 1
        truth = full_reference(rows)
        checked, slow = probe(rows, True)
        require(checked == truth, (rows, checked, truth))
        peak_full = max(peak_full, len(slow))
        if truth is None:
            continue
        valid += 1
        assumed, fast = probe(rows, False)
        require(assumed == truth, (rows, assumed, truth))
        peak_fast = max(peak_fast, len(fast))
        chosen = schedule(assumed)
        last = 0
        for t, mask in enumerate(rows):
            if t in chosen:
                last = t + 1
            require(last == t + 1 or mask >> last & 1, (rows, chosen))
    peaks = [peak_fast, peak_full]
    require(
        peaks == sensitivity(n) == [max(0, 2 * n - 1), n * (n + 1) // 2], (n, peaks)
    )
    return dict(
        horizon=n,
        tables=naive,
        promised=valid,
        max_promised=peak_fast,
        max_validation=peak_full,
    )


def calculate():
    # At t=1 the hidden hole excludes code 1 (paid reset at 0).
    hole = (1, 1)
    require(probe(hole, False)[0] == (0, 0) and probe(hole, True)[0] is None, hole)
    require(probe((0, 1), True)[0] == (1, 2), "unreachable baseline")
    out = [sweep(n) for n in range(6)]
    return json.dumps(out, sort_keys=True, indent=2).encode() + b"\n"


if __name__ == "__main__":
    data = calculate()
    path = Path(__file__).with_name("queries.json")
    require(data == path.read_bytes(), "different scan inventory")
    print("PASS membership scans, one-cell adversaries and query maxima, N=0..5")
