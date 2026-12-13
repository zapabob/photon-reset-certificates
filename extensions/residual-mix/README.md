# Four-stream residual mixing before the FFN write

[Lean](ResidualMix.lean) and [Coq](ResidualMix.v) check one scalar
coordinate of four streams in exact arithmetic. The mixed numerator
uses the same input sum for all four outputs, as in `hp_mix_four`.
Let $J$ be the four-by-four all-ones matrix.

$$
 D=\frac{255}{256}I+\frac{1}{256}\frac J4,\qquad
 1024(Dx)_i=1020x_i+\sum_{j=1}^4 x_j.
$$

The definitions `mix` and `put` return numerators over 1024. Each
input and additive write uses natural coordinates. For signed rational
examples, clear a common positive denominator and shift each vector
by a common offset across its four lanes. `translate` and `putTranslate`
prove that adding offsets $q,r$ to the two inputs shifts the output
by $q+r$. The proofs use cross-products and addition throughout.

## What contracts

`positive`, `diagonal` and `offDiagonal` check the numerators 1021
on the diagonal and 1 elsewhere. `doubleStochastic` checks nonnegativity
and both sums at 1024. `matrixRow` proves equality of each dot product
with the shared-sum formula. `preserves` proves total preservation,
`consensus` fixes constant inputs and `inRange` retains the input bounds.

`difference` cross-adds both sides of the signed pairwise identity.
`span` shows that any minimizing and maximizing lanes remain extrema.
Consequently their separation contracts exactly by $255/256$.

$$
 (Dx)_i-(Dx)_j=\frac{255}{256}(x_i-x_j).
$$

## Boundary at the write

The update is $z=Dx+u$. `putTotal` gives $\sum z_i=\sum x_i+\sum u_i$.
`putBound` proves $z_i-z_j\le(255/256)g+h$ whenever
$x_i-x_j\le g$ and $u_i-u_j\le h$ for nonnegative bounds $g,h$.
Swapping the lanes gives the corresponding two-sided bound.

* `injectionBreak` starts at zero and adds $(1,0,0,0)$, creating a gap.
* `unitTrajectory` and `unboundedConsensus` start at zero and add
  $(1,1,1,1)$ every step. All lanes equal $t$ at step $t$, so zero
  disagreement coexists with unbounded growth.

## Time locality

`coneLocal` assumes the time relation includes the present and the
injection at $t$ depends only on inputs inside that cone. For two
histories agreeing there, the complete update at $t$ agrees too.
This is a one-step dependency statement. A KV selection rule and any
other history-dependent computation must meet its own locality
obligations. The pack makes no claim about floating-point rounding,
CUDA execution, model quality, or equivalence to unmixed decoding.

## Recheck

Run `python -I -B run.py --report local-check.json` here with Python
3.12, Lean 4.36.0 and Coq 8.16.1. Choose an unused output filename.
Use `--lean PATH` or `--coq-image IMAGE` for a local toolchain or a
locally built [Coq image](../../independent/coq-build/Dockerfile).
The Docker path uses one CPU and 512 MiB, with pulls and networking
disabled. Lean uses one worker and trust level zero.

The [verification record](verification.json) binds both source
hashes. The runner checks 32 theorems per kernel, reimports each
compiled module in a fresh process to inspect those theorems and
10 definitions or types, and checks `coqchk -o`. The empty global
axiom inventories are relative to each kernel's inductive rules
and the explicit theorem hypotheses.
