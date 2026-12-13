# Optimal placement with a fixed ranking

This extension is independent of the archived v1.2.0 paper and of the
[KV page residency theorem](../kv-residency/). Page residency preserves
data for a fixed computation. Moving an expert between CPU and GPU can
change rounding. These results alone cannot establish equal logits.

Each item has a natural size and nonnegative natural gain. A Boolean mask
selects each position at most once. For capacity C the recurrence may skip
the first item, or take it and recurse on capacity C minus its size when
it fits. The empty list has gain zero. The formal developments prove
attainment and an upper bound for every feasible mask in
[Lean](Placement.lean) (`dpExact`) and [Coq](Placement.v) (`dp_exact`).
Their arithmetic and induction are over the natural numbers of the two
type theories.

Now place each item on GPU, in RAM or in a file. Let V and U be the sums
of gains of the disjoint GPU and RAM subsets. For nonnegative rates F and H
the score is

$$
(H+F)V+HU = H(V+U)+FV \le H\sum_i p_i + F\operatorname{dp}(C).
$$

If the complement of the **chosen** GPU maximizer fits into RAM,
placing the whole complement there attains the upper bound.
See `twoTierOptimal` and `two_tier_optimal`. A tie in GPU score need
not be a tie in size. For example, two items of sizes 2 and 3 each have
gain 1. With GPU capacity 3 and RAM capacity 2, either maximizes the
GPU score but only choosing the larger item for the GPU lets both fit.

For a Qwen4 placement experiment one can set $p_i=(n-i)w_i$ with
zero-based rank i and size $w_i$ in bytes. Linear rank is a proxy for
future use. The theorems do not verify Python code, a ranking estimator,
mutable cache contents, memory available at launch or inference speed.
When the complement does not fit, the sufficient condition above gives
no certificate for the two-budget optimum.

Run from this directory with Python 3.12, Lean 4.36.0 and Coq 8.16.1.

```sh
python -B -I run.py --lean /path/to/lean
```

To use a previously built [local Coq image](../../independent/coq-build/Dockerfile)
append `--coq-image photon-coq:local`. The runner audits all 14 declarations
in each system and runs `coqchk` in a fresh directory. Both audits check
for global axiom dependencies within their respective foundations.
