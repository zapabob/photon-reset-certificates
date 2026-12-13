# A finite counterexample to shrinking Holm's family after failures

All nine null hypotheses are true. Let $X$ be uniform on the 180
integers $0,\dots,179$. The first three tests represent quality,
the other six represent timing. Every entry in the table is a
**numerator** over 180.

| Test $i$ | Atoms with the low value | Low value | All other atoms |
| --- | --- | ---: | ---: |
| $0,1,2$ | $3i,3i+1,3i+2$ | 3 | 180 |
| $3,\dots,8$ | $i+6$ | 1 | 180 |

All six timing tests are unavailable exactly on $X<9$. A quality
test is always available. The unavailable entries take value 1
after division by 180. In this example they were already 1 there.

## Valid marginal p-values

Both [Lean](Holm180.lean) and [Coq](Holm180.v) count atoms by
recursion from zero. For a score function $v$ and natural numbers
$a,b$, `superUniform` proves

$$
 b\,\#\{x<180:v(x)b\le180a\}\le180a
$$

for each raw numerator and each numerator after missing-value
replacement. For $b>0$ this is the super-uniformity inequality at
the rational threshold $a/b$. The proof is uniform over thresholds.
`support` checks each of the nine small sets. `dominated` also
allows an arbitrary pointwise increase of the numerator. Below
threshold 1 a nonempty tail must be inside that test's low set,
and the threshold must already be at least its probability.
For a real threshold in $[0,1]$, rounding it down to the nearest
multiple of $1/180$ leaves the event unchanged. This last observation
is explanatory and requires no model assumptions.

## Where the error arises

At family size $m$ the first Holm test rejects if the smallest
p-value is at most $1/(20m)$. No rejection occurs if that first
test fails. Under the complete null at least one rejection is
therefore a family-wise error. On this grid the comparison is
$m v\le9$. The computed cutoff is inclusive.

| Rule | $X=0,\dots,8$ | $X=9,\dots,14$ | $X=15,\dots,179$ | Error probability |
| --- | --- | --- | --- | --- |
| Reduce the family to available tests | $m=3$, rejects | $m=9$, rejects | No rejection | $15/180=1/12>5\%$ |
| Retain all nine positions and use 1 for missing timing tests | $m=9$, no rejection | $m=9$, rejects | No rejection | $6/180=1/30<5\%$ |

`cardinality` checks the size of each active set. `threshold`
proves the integer thresholds 3 and 1. `firstIff` relates the
count of qualifying tests to existence of a qualifying index.
`firstMinimum` proves equivalence for any in-range minimizing
index. The missing positions, when filled with 180, cannot pass
either cutoff. `changedCount`, `fixedCount` and `sizeViolation`
check all 180 atoms and compare the two totals to 5%.

## Giving each family its own 5% budget

Consider a second procedure with two fixed families. Apply Holm at
5% to the three quality tests and separately at 5% to the six timing
tests. Count a false rejection in either family as an error across
all nine tests. With the same numerators and missing-value rule,
the first thresholds are $3v\le9$ and $6v\le9$. The latter is
equivalent to $v\le1$ for an integer numerator.

| Error event | Atoms | Probability |
| --- | --- | ---: |
| Any quality rejection | $0,\dots,8$ | $9/180=5\%$ |
| Any timing rejection | $9,\dots,14$ | $6/180=1/30$ |
| Either family rejects | $0,\dots,14$ | $15/180=1/12>5\%$ |

`sixThreshold`, `portionIff` and `splitIff` justify the two first-step
comparisons and their disjunction. `qualityCount` and `timingCount`
count the marginal events. `splitCount` counts their union directly,
without assuming disjointness or independence. `splitViolation`
compares all three probabilities to 5%. The union and the reduced
family above happen to give the same error count in this example.

## Scope

These are complete-null counterexamples to a combined 5% claim.
The first shows how outcome-dependent removal of tests can increase
the error probability. The second shows why separate budgets require
separate claims. The fixed nine-test result is a count on these atoms.
The [separate strong-control proof](control/) covers every fixed
configuration of true and false nulls on a finite uniform space,
including zero true nulls. It states the required marginal validity
assumption and proves it for inclusive ranks under uniform sampling. All the probabilities here
come from the constructed distribution. They give no measured Qwen
error rate and need not be attainable in a particular binomial test.

## Separate bound for an exact two-sided test

`oppositeTail` counts assignments with score at least as extreme as
the observed absolute score. It suffices that the observed assignment
has a distinct in-range partner with the same score. A fixed-point-free
sign reversal is one way to provide the partner. With 512 equiprobable
assignments the observed point and its partner give a tail probability
of at least $2/512=1/256$ by `pairedFloor`. For 8,000 equiprobable
assignments, `pairedFloor8000` gives $2/8000=1/4000$. If $n$ counts
extreme assignments, the second bound is written in both kernels as
$2\cdot(40\cdot100)\le n\cdot(40\cdot100)$ to avoid a large unary
numeral. Additional extreme assignments can increase the tail probability.
The lemmas do not derive a randomization scheme, equiprobability or
exchangeability from the data.

## Recheck

Use Python 3.12, Lean 4.36.0 and Coq 8.16.1. From this directory run

```sh
python -I -B run.py --report local-check.json
```

The destination must be new. The runner supports `--lean PATH`
and `--coq-image IMAGE` for a locally built
[Coq image](../../../independent/coq-build/Dockerfile). Network
access and pulls are disabled for Docker. The container is limited
to one CPU and 512 MiB. [The recorded check](verification.json)
includes the source hashes. The audit covers 26 theorems and 16
definitions per system after a fresh import, with Lean trust level
zero and Coq's independent `coqchk -o` context summary. Empty
global axiom inventories are relative to the inductive rules of
each kernel and the stated hypotheses.
