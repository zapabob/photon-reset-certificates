# Strong family-wise error control on a finite uniform space

[Lean 4](HolmControl.lean) and [Coq](HolmControl.v) prove the same
finite statement of Holm's step-down guarantee at 5%. For every fixed
configuration of true nulls, `strongAll` bounds the probability of
rejecting at least one true null. Missing p-values may depend on the
entire outcome. The procedure replaces them with 1 and retains all
family positions.

## Quantifiers and assumptions

* There are $n>0$ equally probable outcomes $x=0,\ldots,n-1$ and a
  fixed family of $m$ tests. A Boolean mask marks the true nulls.
  Its count $k$ satisfies $0\le k\le m$ by `bounded`. The mask stays
  fixed across outcomes. The theorem quantifies over all such masks.
* Raw p-values are $v_i(x)/d$, where $d>0$ and $0\le v_i(x)\le d$
  are natural numbers. Each true null must satisfy `UniformP` for
  every natural $a$ and every positive natural $b$.

  $$
    b\,\#\{x<n : b v_i(x)\le da\}\le na.
  $$

  This is marginal super-uniformity at rational thresholds. The
  outcomes can couple tests arbitrarily. False nulls have no
  calibration requirement.
* An arbitrary mask $M(i,x)$ replaces $v_i(x)$ by $d$ when missing.
  Write $w_i(x)$ for the resulting numerator. `fillValid` proves
  each tail after replacement is a subset of the corresponding raw
  tail, since $w_i(x)\ge v_i(x)$. The raw values must have a valid
  completion on missing outcomes. If the already filled values
  themselves satisfy the hypotheses, one can provide those values
  with an empty missing mask.
* `Ranked` takes a supplied order $\pi_x$ of the fixed family.
  Every rank is in range, each test occurs, and the filled values
  are nondecreasing in rank. These properties allow arbitrary tie
  breaking. The proof requires only the first two properties.
  It verifies a bound for every allowed order without implementing
  a sorting routine.

## From the step-down rule to a probability bound

Ranks start at zero. `throughIff` and `badIff` express the exact
event of a false rejection. Some rank $r<m$ must carry a true null,
and **every** comparison up to and including $r$ must have passed.

$$
  \forall j\le r,\qquad 20(m-j)w_{\pi_x(j)}(x)\le d.
$$

For $k>0$, `firstTrue` takes the first true rank $s\le r$, even if
the witness $r$ refers to a later rejection. No earlier rank is true.
`rankedCount` uses coverage of the entire family and the finite
union bound to show that the ranked list has at least $k$ true
entries. `suffix` bounds their number by $m-s$. The comparison
at $s$ therefore gives the event inclusion in `firstThreshold`.

$$
 \{\text{any true rejection}\}
 \subseteq
 \bigcup_{i\text{ true}}\{x<n : 20 k\,w_i(x)\le d\}.
$$

`unionBound` counts outcomes by recursion, using `addColumn` to add
one outcome across every test. A covered outcome contributes at
least one to the sum of event counts, even when events overlap.
`marginal` uses the threshold $1/(20k)$ for a true null and the empty
event for a false null. `scaledSum` adds the bounds, yielding
$20 k\,\#\{\text{any true rejection}\}\le k n$. `strong` cancels the
positive $k$. For $k=0$, `noTrue` and `zeroEvent` prove the event
is false at every in-range outcome, and `zeroFWER` gives count zero.
This branch only needs in-range indices. `strongAll` combines both
branches, including the empty family, without dividing by zero.

$$
  20\,\#\{\text{any true rejection}\}\le n.
$$

## Inclusive randomization ranks

For a natural statistic $T_i$ with larger values more extreme,
`rank` counts the observed assignment and all ties.

$$
  v_i(x)=\#\{y<n : T_i(y)\ge T_i(x)\},\qquad d=n.
$$

For a nonempty event $A=\{x<n:b v_i(x)\le na\}$, `minimumOn` chooses
a member $j$ with the smallest statistic in $A$. Every member is
counted by $v_i(j)$, so $b\,\#A\le b v_i(j)\le na$. `rankValid`
also checks the empty event. `strongRanksAll` applies `strongAll`
to these ranks for every $k$, allowing arbitrary missingness after
ranking. For this corollary the same uniform space indexes both the
observed assignment and the full reference enumeration.

The check establishes a finite conditional guarantee. It does not
establish that observed Qwen data follow a given randomization law,
that assignments were exchangeable, or that a selected set of
successful runs gives valid raw p-values. The [180-atom examples](../README.md)
use different family rules and have their own verification record.

## Recheck offline

Use Python 3.12, Lean 4.36.0 and Coq 8.16.1. From this directory run

```sh
python -I -B run.py --report local-check.json
```

Choose an unused output filename. Use `--lean PATH` to select a
toolchain or `--coq-image IMAGE` to use a locally built [Coq image](../../../../independent/coq-build/Dockerfile). The Docker
path disables image pulls and networking and limits Coq to one CPU
and 512 MiB. Lean uses a single worker and trust level zero.

The [receipt](verification.json) records source hashes and versions.
Both systems check 30 named theorems directly, then import the
compiled module in a fresh process and inspect those theorems and
13 definitions or structures. The runner also checks `coqchk -o`
for global axioms and unsafe declarations. Empty global axiom
inventories are relative to each kernel's inductive foundations
and the stated theorem hypotheses.
