"""Direct finite check of suffix rows, disjoint intervals and two exceptions."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import factorial, prod
from pathlib import Path

RESULT = Path(__file__).with_name("results.json")
FREE = None


def require(ok, witness):
    if not ok:
        raise ValueError(witness)


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def trace(plan, n):
    last = FREE
    path = []
    for t in range(n):
        if t in plan:
            last = t
        path.append(last)
    return tuple(path)


def accepted(rows, path):
    return all(last in row for last, row in zip(path, rows, strict=True))


def hits(plan, intervals):
    return all(any(lo <= p <= hi for p in plan) for lo, hi in intervals)


def greedy(intervals):
    # Already in increasing order of right endpoints.
    chosen, witness = [], []
    for lo, hi in intervals:
        if not chosen or chosen[-1] < lo:
            chosen.append(hi)
            witness.append((lo, hi))
    return tuple(chosen), tuple(witness)


def disjoint(intervals):
    covered = set()
    for lo, hi in intervals:
        points = range(lo, hi + 1)
        if not covered.isdisjoint(points):
            return False
        covered.update(points)
    return True


def sweep(n):
    times = range(n)
    plans = [(p, trace(p, n)) for p in subsets(times)]
    require(len(plans) == 2**n, ("plans", n))
    counts = Counter()
    pairs = feasible = packings = 0
    for left in product(*[(FREE, *range(t + 1)) for t in times]):
        rows = [(FREE, *range(t + 1)) if a is FREE else tuple(range(a, t + 1)) for t, a in enumerate(left)]
        intervals = [(a, t) for t, a in enumerate(left) if a is not FREE]
        chosen, witness = greedy(intervals)
        good = []
        for plan, path in plans:
            pairs += 1
            ok = accepted(rows, path)
            require(ok == hits(plan, intervals), ("feasibility", left, plan))
            if ok:
                good.append(plan)
        feasible += len(good)
        best = min(map(len, good))
        largest = 0
        for family in subsets(intervals):
            packings += 1
            if disjoint(family):
                largest = max(largest, len(family))
        require(chosen in good and disjoint(witness), ("witness", left, chosen, witness))
        require(best == len(chosen) == len(witness) == largest, ("optimum", left, best, chosen, largest))
        counts[best] += 1
    families = sum(counts.values())
    require(families == factorial(n + 1) and pairs == families * 2**n, ("counts", n))
    # For a fixed plan, every suffix starting at or below its last choice
    # accepts it. A free choice has one such suffix, a paid s has s + 2.
    dual = sum(prod(1 if s is FREE else s + 2 for s in path) for _, path in plans)
    require(feasible == dual, ("feasible pairs", n))
    # At t the free row has one subfamily choice. Each of t+1 other
    # rows contributes two choices (include or exclude that interval).
    expected = 1
    for t in times:
        expected *= 1 + 2 * (t + 1)
    require(packings == expected, ("interval subsets", n))
    return dict(
        T=n,
        families=families,
        schedule_pairs=pairs,
        feasible_pairs=feasible,
        interval_subsets=packings,
        minimum_count_histogram=[counts[k] for k in range(n + 1)],
    )


def reachability():
    # Two incomparable initial/reset states. Coordinatewise lower tests and
    # identity updates realize the non-suffix table without a scalar order.
    states = {FREE: (1, 0), 0: (0, 1), 1: (0, 0)}
    thresholds = [(0, 1), (1, 0)]
    rows = [
        [i for i in (FREE, *range(t + 1)) if all(v <= lim for v, lim in zip(states[i], bound, strict=True))]
        for t, bound in enumerate(thresholds)
    ]
    require(rows == [[0], [FREE, 1]], rows)
    plans = list(subsets(range(2)))
    good = [p for p in plans if accepted(rows, trace(p, 2))]
    reachable = [[i for i in row if any(trace(p, 2)[t] == i for p in good)] for t, row in enumerate(rows)]
    via_prefix = {FREE}
    for t, row in enumerate(rows):
        via_prefix = (via_prefix | {t}).intersection(row)
        require(via_prefix == set(reachable[t]), ("reachability", t))
    naive = [(min(row), t) for t, row in enumerate(rows) if FREE not in row]
    corrected = [(min(row), t) for t, row in enumerate(reachable) if FREE not in row]
    naive_good = [p for p in plans if hits(p, naive)]
    require(naive_good == [(0,), (0, 1)] and good == [(0, 1)], (naive_good, good))
    require(good == [p for p in plans if hits(p, corrected)], corrected)
    return dict(
        accepted=rows,
        reachable=reachable,
        naive_intervals=naive,
        reachable_intervals=corrected,
        naive_schedules=naive_good,
        feasible_schedules=good,
    )


def radius(last_gain):
    initial, reset, bound = 2, (0, 1), (2, 1)
    values = [[initial, *reset[: t + 1]] for t in range(2)]
    rows = [
        [s for s, x in zip((FREE, *range(t + 1)), row, strict=True) if x <= bound[t]] for t, row in enumerate(values)
    ]
    require(rows == [[FREE, 0], [0, 1]], rows)
    require(all(y <= x or y <= reset[t] for t, row in enumerate(values) for x, y in combinations(row, 2)), values)
    require(values[1][2] > values[1][1], "expected loss of monotone improvement")
    intervals = [(min(row), t) for t, row in enumerate(rows) if FREE not in row]
    chosen, _ = greedy(intervals)
    good = {}
    for plan in subsets(range(2)):
        x, scores = initial, []
        for t, gain in enumerate((1, last_gain)):
            if t in plan:
                x = reset[t]
            scores.append(x)
            x *= gain
        passes = all(a <= b for a, b in zip(scores, bound, strict=True))
        require(passes == hits(plan, intervals), (plan, scores))
        if passes:
            good[plan] = dict(paid=plan, scoring=scores, terminal=x)
    best = [p for p in good if len(p) == min(map(len, good))]
    require(best == [(0,), (1,)] and chosen == (1,), best)
    require(good[(0,)]["terminal"] == 0 and good[chosen]["terminal"] == last_gain, good)
    optimal = good[chosen]["terminal"] == min(good[p]["terminal"] for p in best)
    require(optimal == (last_gain == 0), ("terminal radius", last_gain))
    return dict(
        final_multiplier=last_gain,
        accepted=rows,
        early=good[(0,)],
        greedy=good[chosen],
        greedy_minimizes_terminal_at_minimum_count=optimal,
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write-new", action="store_true", help="Create results.json only if absent")
    args = cli.parse_args()
    require(trace((), 1) == (FREE,) and trace((0,), 1) == (0,), "free versus paid zero")
    totals = {}
    sweeps = [sweep(n) for n in range(7)]
    for start, count, pairs in ((0, 5913, 347741), (1, 5912, 347740)):
        summary = {
            k: sum(row[k] for row in sweeps[start:])
            for k in ("families", "schedule_pairs", "feasible_pairs", "interval_subsets")
        }
        require((summary["families"], summary["schedule_pairs"]) == (count, pairs), summary)
        totals[f"T={start}..6"] = summary
    report = dict(totals=totals, by_horizon=sweeps, reachability=reachability(), radius=[radius(1), radius(0)])
    encoded = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")
    if args.write_new:
        with RESULT.open("xb") as stream:
            stream.write(encoded)
    require(RESULT.read_bytes() == encoded, "recorded results differ")
    print("PASS", json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
