"""Exhaustive finite checks for reachable last resets, with no random sampling.

Run with Python 3.10+ and no arguments. A row at time t accepts a subset
of {-1, 0, ..., t}, where -1 means never. It always accepts t. Each plan
is an integer with bit s set exactly when it pays to reset at time s.
For efficiency a family of plans is a second bitset, with bit p for plan p.
Only the Python standard library is needed. Any discrepancy raises an error
even with python -O. The reported counts describe a finite domain only.
"""

import json
from itertools import product

NEVER = -1


def check(condition, what, witness):
    if not condition:
        raise RuntimeError(f"{what}: {witness!r}")


def family(plans):
    return sum(1 << p for p in plans)


def choices(t):
    """The t+1 optional columns are never and the strictly earlier times."""
    for optional in range(1 << (t + 1)):
        yield frozenset({t} | {j for j in range(NEVER, t) if optional & (1 << (j + 1))})


def sweep(n):
    plans = range(1 << n)
    full = family(plans)
    # Precompute each column by reading each plan directly, without the K recurrence.
    last = [[max((s for s in range(t + 1) if p & (1 << s)), default=NEVER)
             for p in plans] for t in range(n)]
    column = [{s: family(p for p in plans if last[t][p] == s) for s in range(NEVER, t + 1)}
              for t in range(n)]
    rows = [[(row, family(p for p in plans if last[t][p] in row)) for row in choices(t)]
            for t in range(n)]
    supersets = [family(q for q in plans if (p & q) == p) for p in plans]
    # Never is free. If the minimum is -1 there is no interval to hit.
    hits = [{left: full if left == NEVER else
             family(p for p in plans if any(p & (1 << s) for s in range(left, t + 1)))
             for left in range(NEVER, t + 1)} for t in range(n)]
    count = closed = raw = feasible_pairs = greedy_pairs = 0
    for matrix in product(*rows):
        count += 1
        feasible = full
        for _, allowed in matrix:
            feasible &= allowed
        good = [p for p in plans if feasible & (1 << p)]
        check(bool(good), "no feasible plan", matrix)
        feasible_pairs += len(good)
        upward = all(supersets[p] & ~feasible == 0 for p in good)

        reachable = frozenset({NEVER})
        tail = raw_tail = True
        hitting = full
        greedy = online = 0
        for t, (row, _) in enumerate(matrix):
            # All future rows can be met by an immediate reset. Consequently
            # considering complete feasible plans here gives the same set.
            direct = {j for j, members in column[t].items() if members & feasible}
            reachable = (reachable & row) | {t}
            check(reachable == direct, "K recurrence", (matrix, t, reachable, direct))
            left = min(direct)
            tail &= all(j in row for j in range(left, t + 1))
            raw_tail &= len(row) == t - min(row) + 1
            hitting &= hits[t][left]
            if left != NEVER and not any(greedy & (1 << s) for s in range(left, t + 1)):
                greedy |= 1 << t
            if last[t][online] not in row:
                online |= 1 << t

        check(upward == tail == (feasible == hitting), "closure, suffix and piercing", matrix)
        check(not raw_tail or upward, "raw suffix sufficiency", matrix)
        raw += int(raw_tail)
        if not upward:
            continue
        closed += 1
        greedy_pairs += len(good)
        check(greedy == online and greedy in good, "right endpoints versus online resets", matrix)
        check(greedy.bit_count() == min(p.bit_count() for p in good), "minimum cost", matrix)
        for t in range(n):
            prefix = (1 << (t + 1)) - 1
            check((greedy & prefix).bit_count() == min((p & prefix).bit_count() for p in good),
                  "minimum prefix count", (matrix, t))
    check(count == 1 << (n * (n + 1) // 2), "matrix count", (n, count))
    return dict(n=n, matrices=count, plans_tested=count * len(plans), feasible_pairs=feasible_pairs,
                upward=closed, raw_suffix=raw, upward_with_raw_hole=closed - raw,
                non_upward=count - closed, feasible_pairs_in_upward=greedy_pairs)


def trace(initial, eta, bounds, gains, paid):
    """Direct radius dynamics. Include the last update in the terminal radius."""
    x, safe = initial, True
    radii = []
    for t, (reset, bound, gain) in enumerate(zip(eta, bounds, gains, strict=True)):
        if t in paid:
            x = reset
        radii.append(x)
        safe &= x <= bound
        x *= gain
    return radii, x, safe


def observed(initial, eta, bounds, gains):
    """Compute raw rows separately from globally feasible last-reset columns."""
    n = len(eta)
    possible = [set() for _ in range(n)]
    raw = [set() for _ in range(n)]
    feasible = []
    for flags in product((False, True), repeat=n):
        paid = tuple(t for t, flag in enumerate(flags) if flag)
        radii, _, ok = trace(initial, eta, bounds, gains, paid)
        if ok:
            feasible.append(paid)
        for t, radius in enumerate(radii):
            j = max((s for s in paid if s <= t), default=NEVER)
            if radius <= bounds[t]:
                raw[t].add(j)
            if ok:
                possible[t].add(j)
    return raw, possible, feasible


def controls():
    # A raw hole at t=3 is harmless. Every feasible plan already paid at t=2.
    raw, reachable, good = observed(3, (1, 2, 0, 1), (3, 3, 0, 1), (1, 1, 1, 1))
    check(raw[3] == {0, 2, 3} and reachable[3] == {2, 3} and reachable[2] == {2}
          and len(good) == 8 and all(2 in p for p in good), "masked hole", (raw, reachable, good))

    # Cheapest does not mean smallest radius. Both singleton plans cost one.
    pair = []
    for last_gain in (1, 0):
        args = (2, (0, 1), (2, 1), (1, last_gain))
        early = trace(*args, (0,))
        greedy = trace(*args, (1,))
        check(early == ([0, 0], 0, True) and greedy == ([2, 1], last_gain, True)
              and not trace(*args, ())[2], "equal-cost radii", (early, greedy))
        pair.append([early[1], greedy[1]])

    # Adding the first reset destroys safety of the empty plan.
    two = (0, (1, 0), (1, 0), (1, 1))
    check(trace(*two, ())[2] and not trace(*two, (0,))[2], "lost closure", two)

    # A falsification control for extending minimum-count greediness to all rows.
    three = (3, (0, 2, 0), (3, 2, 0), (1, 1, 1))
    _, _, feasible = observed(*three)
    check(trace(*three, (1, 2)) == ([3, 2, 0], 0, True) and (0,) in feasible
          and () not in feasible and (0, 1) not in feasible, "extra reset", feasible)

    # Tripling the radius makes the last reset at t=2 fail in both runs.
    four = ((0, 0, 1, 0), (2,) * 4, (1, 1, 3, 1))
    _, k, plans = observed(1, *four)
    check(k[3] == {0, 1, 3} and () not in plans and trace(0, *four, ())[2]
          and trace(0, *four, (2,)) == ([0, 0, 1, 3], 3, False), "tripled radius", k)
    return dict(masked_A3=sorted(raw[3]), masked_K3=sorted(reachable[3]),
                terminal_early_then_greedy=pair, adding_reset_can_fail=True,
                greedy_vs_best_without_closure=[2, 1], tripled_K3=sorted(k[3]))


def main():
    print(json.dumps({"controls": controls(), "enumeration": [sweep(n) for n in range(1, 6)]},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
