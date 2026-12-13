"""Verify the archived STOP aggregate offline. Success reproduces STRICT_FAIL."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


SOURCE_SHA256 = "9d31c1f9364b9bce9a289333933d918905ed0be62398e7d00a6791b52e694657"
METRICS = (
    "output_equal",
    "winner_equal",
    "bits_equal",
    "numeric_equal",
    "both_strict_gaps",
    "four_fingerprints_equal",
)
STATES = ("gdn", "kv", "ple", "pooled")


def need(condition, label):
    if not condition:
        raise ValueError(label)


def check_partition(groups, sizes, totals):
    need(set(groups) == set(sizes), "missing or extra group")
    for name, group in groups.items():
        n = sizes[name]
        matches = group["fingerprint_matches"]
        need(group["pairs"] == n and set(matches) == set(STATES), name)
        counts = [group[k] for k in METRICS] + list(matches.values())
        need(all(type(c) is int and 0 <= c <= n for c in counts), name)
        need(group["bits_equal"] <= group["numeric_equal"], "bit equality")
        need(group["both_strict_gaps"] <= group["winner_equal"], "gap implication")
        # Bound the intersection using only the four marginal counts.
        lower = n - sum(n - c for c in matches.values())
        need(lower <= group["four_fingerprints_equal"] <= min(matches.values()), name)
    for k in ("pairs", *METRICS):
        need(sum(g[k] for g in groups.values()) == totals[k], k)
    for k in STATES:
        count = sum(g["fingerprint_matches"][k] for g in groups.values())
        need(count == totals["fingerprint_matches"][k], k)


def check(data):
    t = data["totals"]
    check_partition(
        data["by_phase"],
        dict(baseline=9, boundary=9, branch=3, cap=3, continuation=3),
        t,
    )
    check_partition(
        data["by_group"],
        dict(within=6, stopped_vs_matched=7, stopped_vs_fresh=7, matched_vs_fresh=7),
        t,
    )
    need(
        data["processes"] == 3
        and data["requests"] == 28
        and data["verified_drops"] == 2,
        "coverage",
    )
    need(
        t["pairs"] == 27
        and t["bits_equal"] == 25
        and t["four_fingerprints_equal"] == 20,
        "parity counts",
    )
    need(
        t["output_equal"] == t["winner_equal"] == t["both_strict_gaps"] == 27,
        "agreement counts",
    )
    d = data["numerically_different_pairs"]
    need(t["pairs"] - t["numeric_equal"] == d["pairs"] == 2, "unequal rows")
    need(
        d["min_changed_coordinates"] == data["row_width"] == 248320,
        "changed coordinates",
    )
    need(d["min_top_two_gap"] > 2 * d["max_abs_error"] > 0, "gap for unequal rows")
    need(
        data["cap_witness"] is True and data["continuation_equal"] is True,
        "cap witness",
    )
    exact = all(
        t[k] == t["pairs"]
        for k in (
            "output_equal",
            "winner_equal",
            "bits_equal",
            "four_fingerprints_equal",
        )
    )
    need(data["strict_parity"] is exact is False, "strict verdict")


def main():
    raw = Path(__file__).with_name("results.json").read_bytes()
    need(sha256(raw).hexdigest() == SOURCE_SHA256, "changed public summary")
    check(json.loads(raw, parse_float=Fraction))
    print("STRICT_FAIL reproduced from public aggregates (no private rows)")
    print(
        "27 pairs, 27 equal outputs, 25 bitwise-equal first rows, 20 matching fingerprint sets"
    )
    print(
        "Both strict gaps reported in 27 pairs. Extrema check covers the 2 numerically unequal pairs."
    )


if __name__ == "__main__":
    main()
