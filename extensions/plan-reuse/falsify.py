"""Exhaustive finite checks for the certificate and interval definitions.

Python 3.12, standard library only. Fixed domains. No sampling or timings.
"""
from collections import Counter
from itertools import product
import json


def check(condition, case):
    if not condition:
        raise AssertionError(case)


def wins(allowed, scores, x):
    return x in allowed and all(scores[y] <= scores[x] for y in allowed)


def transfers():
    domains = [tuple(i for i in range(2) if mask & (1 << i)) for mask in range(4)]
    values = list(product(range(3), repeat=2))
    counts = Counter()
    for a, b, f, g, x in product(domains, domains, values, values, range(2)):
        counts["comparisons"] += 1
        if a == b and all(f[i] == g[i] for i in a):
            counts["matched"] += 1
            check(wins(a, f, x) == wins(b, g, x), (a, b, f, g, x))
        if not wins(a, f, x) or x not in b:
            continue
        if set(b) <= set(a) and all(g[i] + f[x] <= f[i] + g[x] for i in b):
            counts["restricted"] += 1
            check(wins(b, g, x), (a, b, f, g, x))
        if f[x] == g[x] and not wins(b, g, x):
            counts["old_value_preserved_but_winner_lost"] += 1
    return dict(counts)


def intervals():
    choices = [range(a, b + 1) for a in range(4) for b in range(a, 4)]
    counts = Counter()
    for box in product(choices, repeat=3):
        counts["boxes"] += 1
        safe = True
        for vector in product(*box):
            counts["vectors_with_multiplicity"] += 1
            if not wins(range(3), vector, 0):
                safe = False
        floor = box[0][0]
        rival = max(i[-1] for i in box[1:])
        check(safe == (floor >= rival), box)
        if safe:
            counts["robust"] += 1
            if floor == rival:
                counts["robust_with_boundary_tie"] += 1
        else:
            corner = (floor, box[1][-1], box[2][-1])
            check(not wins(range(3), corner, 0), box)
            counts["adverse_corners"] += 1
    return dict(counts)


if __name__ == "__main__":
    print(json.dumps({"transfers": transfers(), "intervals": intervals()},
                     sort_keys=True, indent=2))
