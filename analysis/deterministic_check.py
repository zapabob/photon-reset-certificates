"""Finite, deterministic cross-checks of score and reset certificates.

Run with Python 3.10 or later using only the standard library. The checker
transcribes the Lean definitions. Its oracles compare perturbed scores and
enumerate fixed action words directly. See deterministic_plan.md for scope.
"""
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PIN = "ce5275568839c0ea2c849d233377e30bef2255b8e28aeedc4e1784c0ca72956d"


class Mismatch(Exception):
    pass


def require(ok, claim, *inputs):
    if not ok:
        raise Mismatch(json.dumps({"failed": claim, "inputs": inputs}, sort_keys=True))


def checker(scores, error):
    """A distinguished winner, then its indexed rivals. Ties fail."""
    passed, first = True, None
    for j, rival in enumerate(scores[1:]):
        bit = scores[0] > rival + 2 * error
        passed = bit and passed
        if first is None and not bit:
            first = j
    return passed, first


def trace_checker(trace):
    passed, first = True, None
    for t, (scores, error) in enumerate(trace):
        ok, j = checker(scores, error)
        passed = ok and passed
        if first is None and not ok:
            first = (t, j)
    return passed, first


def concrete_failure(row):
    """Direct comparisons on one perturbed table. No reference gap is used."""
    failures = [j for j, rival in enumerate(row[1:]) if row[0] <= rival]
    return failures[0] if failures else None


def rows(levels, errors):
    for n in range(3):
        yield from product(product(range(levels), repeat=n + 1), range(errors))


def perturbations(scores, error):
    choices = [tuple(a for a in range(x + error + 1) if abs(a - x) <= error)
               for x in scores]
    return tuple((values, concrete_failure(values)) for values in product(*choices))


def corner(scores, error):
    values = (max(0, scores[0] - error),) + tuple(v + error for v in scores[1:])
    require(all(a >= 0 and abs(x - a) <= error for x, a in zip(scores, values)),
            "corner admissibility", scores, error, values)
    return values


def boxes():
    references = robust = concrete = violations = clipped = 0
    for scores, error in rows(5, 3):
        references += 1
        options = perturbations(scores, error)
        failures = [j for _, j in options if j is not None]
        expected = min(failures, default=None)
        answer = checker(scores, error)
        require(answer == (not failures, expected), "box verdict or first rival",
                scores, error, answer, expected)
        require(concrete_failure(corner(scores, error)) == expected,
                "box corner", scores, error)
        robust += answer[0]
        concrete += len(options)
        violations += len(failures)
        clipped += scores[0] < error
    require((references, concrete) == (465, 14263), "box coverage", references, concrete)
    return dict(references=references, robust=robust, rejected=references - robust,
                clipped_winner_references=clipped, concrete=concrete,
                concrete_with_nonwin=violations)


def first_in_table(table):
    for t, (_, j) in enumerate(table):
        if j is not None:
            return t, j
    return None


def traces():
    # Each cache entry retains all concrete score rows, including repeats of
    # the same failure index. The outer loop visits the entire time product.
    options = {row: perturbations(*row) for row in rows(4, 2)}
    require(len(options) == 168 and sum(map(len, options.values())) == 1547,
            "trace alphabet")
    references = robust = concrete = violations = 0
    by_horizon = []
    for length in range(3):
        start_references, start_concrete = references, concrete
        for trace in product(options, repeat=length):
            references += 1
            expected = None
            for table in product(*(options[row] for row in trace)):
                concrete += 1
                bad = first_in_table(table)
                if bad is not None:
                    violations += 1
                    if expected is None or bad < expected:
                        expected = bad
            answer = trace_checker(trace)
            require(answer == (expected is None, expected), "trace verdict or diagnostic",
                    trace, answer, expected)
            joint = tuple(corner(*row) for row in trace)
            observed = first_in_table((a, concrete_failure(a)) for a in joint)
            require(observed == expected, "trace corner", trace, joint, observed, expected)
            robust += answer[0]
        counts = references - start_references, concrete - start_concrete
        require(counts == (168 ** length, 1547 ** length), "trace horizon", length, counts)
        by_horizon.append(dict(length=length, references=counts[0], concrete=counts[1]))
    require((references, concrete) == (28393, 2394757), "trace coverage", references, concrete)
    return dict(references=references, robust=robust, rejected=references - robust,
                concrete=concrete, concrete_with_nonwin=violations, by_horizon=by_horizon)


def laws(model):
    initial, floor, limits, gains, increments = model
    # Monotonicity and downward closure hold by construction on this domain.
    return (initial >= floor[0],
            all(floor[t] <= limit for t, limit in enumerate(limits)),
            all(floor[t + 1] <= gains[t] * floor[t] + increments[t]
                for t in range(len(limits))))


def greedy(model):
    """Encode each changing threshold T by the score pair (2 T + 1, 0)."""
    radius, floor, limits, gains, increments = model
    bits, path = [], [(0, radius)]
    count = 0
    for t, limit in enumerate(limits):
        pair = (2 * limit + 1, 0)
        passed = checker(pair, radius)[0]
        require(passed == (radius <= limit), "incoming safety", model, t, radius)
        bits.append(int(not passed))
        if not passed:
            count += 1
            radius = floor[t]
        require(radius <= limit and checker(pair, radius)[0], "greedy feasibility", model, t)
        radius = gains[t] * radius + increments[t]
        path.append((count, radius))
    return tuple(bits), path


def replay(model, bits):
    """Independent action-word oracle. Carry on even after the first failure."""
    radius, floor, limits, gains, increments = model
    passed = True
    yield (0, radius), passed
    for t, reset in enumerate(bits):
        used = floor[t] if reset else radius
        if used > limits[t]:
            passed = False
        radius = gains[t] * used + increments[t]
        yield (sum(bits[:t + 1]), radius), passed


def legal_count(floors):
    # Given adjacent floors a,b, all 4 gain/increment pairs work if b=0.
    # For b=1 the valid choices number 2 at a=0 and 3 at a=1.
    return sum((4 - f[0]) * prod((3 - a) * (4 if b == 0 else 2 + a)
                                 for a, b in zip(f, f[1:])) for f in floors)


def schedules():
    words = tuple(product(range(2), repeat=3))
    floors = tuple(product(range(2), repeat=4))
    limits = tuple(product(range(3), repeat=3))
    raw = legal = changing_thresholds = changing_floors = paths = feasible = 0
    visits = feasible_visits = distinct = distinct_feasible = ties = 0
    histogram = [0] * 4
    for model in product(range(4), floors, limits, words, words):
        raw += 1
        if not all(laws(model)):
            continue
        legal += 1
        changing_thresholds += len(set(model[2])) > 1
        changing_floors += len(set(model[1])) > 1
        greedy_word, greedy_path = greedy(model)
        minima = [None] * 4
        for bits in words:
            paths += 1
            for k, (state, ok) in enumerate(replay(model, bits)):
                visits += 1
                # Exactly one completion per prefix has an all-zero suffix.
                representative = not any(bits[k:])
                distinct += representative
                count, radius = state
                require(radius >= model[1][k], "radius floor", model, bits, k, state)
                if bits == greedy_word:
                    require(ok and state == greedy_path[k], "greedy path", model, bits, k)
                if not ok:
                    continue
                feasible_visits += 1
                distinct_feasible += representative
                feasible += k == 3
                g_count, g_radius = greedy_path[k]
                require(g_count <= count and (g_count != count or g_radius <= radius),
                        "prefix dominance", model, bits, k, greedy_path[k], state)
                ties += g_count == count
                if minima[k] is None or state < minima[k]:
                    minima[k] = state
        require(greedy_path == minima, "prefix optima", model, greedy_path, minima)
        require(sum(greedy_word) == minima[-1][0], "final reset minimum", model)
        histogram[sum(greedy_word)] += 1
    require(raw == 110592 and legal == legal_count(floors), "model coverage", raw, legal)
    require(paths == 8 * legal and visits == 4 * paths and distinct == 15 * legal,
            "policy coverage", legal, paths, visits, distinct)
    require(feasible >= legal and changing_floors and changing_thresholds,
            "missing schedule cases")
    return dict(parameter_tuples=raw, legal_models=legal, excluded=raw - legal,
                changing_threshold_models=changing_thresholds, changing_floor_models=changing_floors,
                full_trajectories=paths, feasible_full_trajectories=feasible,
                floor_checks=visits, feasible_prefix_visits=feasible_visits,
                equal_count_prefix_visits=ties, distinct_prefixes=distinct,
                distinct_feasible_prefixes=distinct_feasible, prefix_minima=4 * legal,
                models_by_minimum_resets_0_to_3=histogram)


def reset_control(model, costs):
    bits, _ = greedy(model)
    feasible = [word for word in product(range(2), repeat=len(costs))
                if list(replay(model, word))[-1][1]]
    price = lambda word: sum(c * b for c, b in zip(costs, word))
    best = min(feasible, key=price)
    require(bits in feasible, "control feasibility", model)
    return dict(greedy=bits, best=best, greedy_cost=price(bits), minimum_cost=price(best),
                minimum_count=min(map(sum, feasible)))


def controls():
    missing_floor = (3, (0, 2, 0, 0), (3, 2, 0), (1, 1, 1), (0, 0, 0))
    require(laws(missing_floor) == (True, True, False), "floor control assumptions")
    floor = reset_control(missing_floor, (1, 1, 1))
    require((floor["greedy_cost"], floor["minimum_cost"]) == (2, 1), "floor control", floor)

    uneven = (1, (0, 0, 0), (1, 0), (1, 1), (0, 0))
    require(all(laws(uneven)), "weighted control assumptions")
    weighted = reset_control(uneven, (1, 2))
    require((weighted["greedy_cost"], weighted["minimum_cost"]) == (2, 1) and
            sum(weighted["greedy"]) == sum(weighted["best"]) == weighted["minimum_count"] == 1,
            "cost control", weighted)

    shifted = [(2 + s, 1 + s) for s in (-1, 0, 1)]
    require(not checker((2, 1), 1)[0] and all(a > b for a, b in shifted),
            "correlated control")
    tie = corner((3, 1), 1)
    weak_passes = 3 >= 1 + 2 * 1
    require(weak_passes and not checker((3, 1), 1)[0] and tie == (2, 2), "tie control")
    clipped = corner((1, 0), 2)
    require(not checker((1, 0), 2)[0] and clipped == (0, 2), "clipped control")
    return dict(no_floor_step=floor, weighted_cost=weighted,
                correlated=dict(shifts=shifted, all_preserve_order=True, box_passes=False),
                tie=dict(corner=tie, weak_passes=weak_passes, strict_passes=False),
                clipped=dict(corner=clipped, strict_passes=False))


def main():
    digest = sha256((HERE / "deterministic_plan.md").read_bytes()).hexdigest()
    recorded = (HERE / "deterministic_plan.sha256").read_text(encoding="ascii")
    require(digest == PIN and recorded == PIN + "  deterministic_plan.md\n", "plan digest")
    report = dict(plan_sha256=digest, program_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  boxes=boxes(), traces=traces(), schedules=schedules(), controls=controls(),
                  discrepancies=0, verdict="PASS")
    data = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")
    output = HERE / "deterministic_results.json"
    if output.exists():
        require(output.read_bytes() == data, "saved result differs from replay")
    else:
        with output.open("xb") as f:
            f.write(data)
    print("PASS", output.name, sha256(data).hexdigest())


if __name__ == "__main__":
    try:
        main()
    except Mismatch as exc:
        print(exc, file=sys.stderr)
        raise SystemExit(1)
