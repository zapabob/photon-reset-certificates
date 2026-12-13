"""Finite challenge to four deterministic query bounds. Python >=3.10."""

from functools import lru_cache
import json
from pathlib import Path


def require(test, witness):
    if not test:
        raise ValueError(witness)


def depth(data, width):
    """Exact minimax over all decision trees. Keys index type-compatible inputs."""

    @lru_cache(None)
    def visit(cube):
        if len({data[i] for i in cube}) <= 1:
            return 0
        best = width + 1
        for j in range(width):
            a = tuple(i for i in cube if not (i >> j) & 1)
            if not a or len(a) == len(cube):
                continue
            b = tuple(i for i in cube if (i >> j) & 1)
            best = min(best, 1 + max(visit(a), visit(b)))
        return best

    return visit(tuple(data))


def suffix(test, i, n):
    """Decide nondecreasing order of an odd number of independent bits."""
    if n == 1:
        return True
    if test(i + 1):
        return all(test(k) for k in range(i + 2, i + n))
    return not test(i) and suffix(test, i + 2, n - 2)


def recognize(read, T):
    """Leave exactly one source bit unexamined in the odd worst case."""
    m = 0
    for t in range(T):
        if t == T - 1 and T % 2 and m == 0:
            return suffix(lambda j: read(t, j), 0, T)
        accepts = False
        for j in range(m, t + 1):
            if read(t, j):
                accepts = True
            elif accepts:
                return False
            else:
                m = j + 1
    return True


def check(T):
    M = T * (T + 1) // 2
    decisions = range(T)
    plans = range(1 << T)
    last = [
        tuple((p & ((1 << (t + 1)) - 1)).bit_length() for t in decisions) for p in plans
    ]
    supersets = [tuple(q for q in plans if (p & q) == p) for p in plans]
    tasks = [dict() for _ in range(4)]
    num_closed = signed = robust = 0
    worst = [0, 0, 0, 0]
    bound = [T, max(0, 2 * T - 1), M - T % 2, M]
    for matrix in range(1 << M):

        def bit(t, i):
            return i == t + 1 or bool(matrix >> (t * (t + 1) // 2 + i) & 1)

        feasible = {p for p in plans if all(bit(t, last[p][t]) for t in decisions)}
        interior = {p for p in feasible if all(q in feasible for q in supersets[p])}
        h = [
            max((j + 1 for j in range(t + 1) if not bit(t, j)), default=0)
            for t in decisions
        ]
        require(
            interior
            == {p for p in plans if all(last[p][t] >= h[t] for t in decisions)},
            matrix,
        )
        robust += len(interior)
        closed = feasible == interior
        minima = tuple(min(last[p][t] for p in feasible) for t in decisions)
        if closed and (T % 2 == 0 or (matrix >> (M - 1)) == 1):
            signed += (-1) ** (matrix.bit_count() - T % 2)
        visited = set()

        def read(t, j):
            require(0 <= j <= t and (t, j) not in visited, (T, matrix, t, j))
            visited.add((t, j))
            return bit(t, j)

        require(closed == recognize(read, T), (T, matrix, "recognition"))
        worst[2] = max(worst[2], len(visited))
        visited.clear()
        frontier = []
        start = 0
        for t in decisions:
            values = [j for j in range(start, t + 1) if read(t, j)] + [t + 1]
            start = values[0]
            if len(values) != t + 2 - start:
                frontier = None
                break
            frontier.append(start)
        require((frontier is not None) == closed, (T, matrix, "validated"))
        if closed:
            require(tuple(frontier) == minima, (T, matrix, "minima"))
        worst[3] = max(worst[3], len(visited))
        if T <= 4:
            tasks[2][matrix] = closed
            tasks[3][matrix] = minima if closed else None
        if not closed:
            continue
        num_closed += 1
        visited.clear()
        p = 0
        for t in decisions:
            if not read(t, p.bit_length()):
                p |= 1 << t
        require(
            p in feasible and p.bit_count() == min(q.bit_count() for q in feasible),
            (T, matrix, "greedy"),
        )
        worst[0] = max(worst[0], len(visited))
        if T <= 4:
            tasks[0][matrix] = p.bit_count()
            tasks[1][matrix] = minima
        visited.clear()
        m = 0
        for t in decisions:
            while m <= t and not read(t, m):
                m += 1
            require(m == minima[t], (T, matrix, "scan"))
        worst[1] = max(worst[1], len(visited))
    require(worst == bound and abs(signed) == 1, (T, worst, bound, signed))
    minimax = [depth(tasks[i], M) for i in range(4)] if T <= 4 else None
    if minimax is not None:
        require(minimax == bound, (T, minimax, bound))
    return {
        "T": T,
        "tables": 1 << M,
        "closed": num_closed,
        "interior_plan_pairs": robust,
        "alternating_sum": signed,
        "max_probes": worst,
        "minimax": minimax,
    }


if __name__ == "__main__":
    results = {
        "order": ["cost", "minima", "recognition", "recognition+minima"],
        "results": [check(t) for t in range(6)],
    }
    require(
        (json.dumps(results, indent=2) + "\n").encode()
        == Path(__file__).with_suffix(".json").read_bytes(),
        "minimax records",
    )
    print("PASS full schedule oracle up to five rows, minimax depths up to four")
