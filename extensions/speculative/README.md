# What can a speculative decoder safely publish?

This supplement extends the [v1.2 article](https://doi.org/10.5281/zenodo.25150207).
Its four modules separate a fixed-point statement, the publication rule,
a cache model and the unit-cost lower bound. The two kernels check separate
implementations. We do not prove that the implementations are equivalent.

## Fixed-length parallel iteration

Fix the prompt, weights, evaluator, all external inputs and a deterministic
tie rule. Use zero-based coordinates on the candidate block of length $K$.
The next-token function $f$ defines $T(z)_i=f(h,z_{<i})$. In
[CausalJacobi.lean](CausalJacobi.lean) and [CausalJacobi.v](CausalJacobi.v),
strict causality only requires that agreement below $i<K$ implies agreement
of the outputs at $i$. The semantics outside this finite prefix are free.

If two iterates agree on the first $j<K$ positions, one parallel update
extends the agreement to $j+1$. Thus $T^K$ sends every seed to the same
first $K$ coordinates. Taking $T(z)$ as a second seed gives fixedness,
and applying the argument to any fixed point gives uniqueness on the block.
The map that writes 1 at index zero and copies the predecessor elsewhere
requires exactly $K$ iterations from all zeroes. Its candidate $(1,0)$
solves the first equation only. A rule that can read its own proposed
coordinate need not have a unique solution.

This interpretation follows [Santilli et al. (2023)](https://arxiv.org/abs/2305.10427).
[Fu et al. (2024)](https://arxiv.org/abs/2402.02057) develop a related
lookahead method. We make no priority claim for Jacobi decoding.
The iteration bound measures parallel updates. It implies no timing or
speedup bound for any implementation.

## A window with a pending input

[SpeculativePrefix.lean](SpeculativePrefix.lean) and
[SpeculativePrefix.v](SpeculativePrefix.v) allow an arbitrary proposal.
If $r$ of $D$ candidates match the verifier from the left, the untruncated
window has $r+1$ outputs. The last is a correction for $r<D$ or a bonus
for $r=D$. When comparing this window with a fixed-length system of
$K$ equations, count at most $K$ rows. In particular the bonus for
$D=K$ belongs to equation $K+1$ in one-based numbering.
A stop token or budget can shorten publication, even to zero.
Each published row needs a verifier guarantee, including a published
correction or bonus. With one pending token in a context of length
$L=b+1$, the untruncated commit consumes $b+(r+1)=L+r$ inputs.
The last output is pending. The identity says nothing about an
implementation that commits more rows than it publishes.

For a fixed reference prefix the verifier predicts from that prefix alone.
Under this history invariant, agreement on every published reference row
is equivalent to equality of the emitted prefix with sequential greedy
decoding of the same length. Windows may be chained only if the next
call reestablishes the invariant. If each call advances by one or more
positions, $K$ output positions take at most $K$ calls. A wrong first
proposal on every call attains that bound. This counting observation
excludes cancellation, empty calls and early termination before the goal.

A strict top-two gap greater than twice a valid coordinate error bound
suffices for an individual greedy decision. An implementation using
layerwise error propagation must cover the routed branches, state
errors and arithmetic differences for that row. For example a verified
state radius $R$, head gain $G$ and additional logit error $e$ give the
sufficient condition $\Delta>2(GR+e)$. Differences from batching must
enter the bound at the level where they occur. We supply no measured
Qwen4 radii. No one-step theorem assumes that an arbitrary causal
verifier agrees with a different reference model.

## Cache and auxiliary state

[PrefixKV.lean](PrefixKV.lean) and [PrefixKV.v](PrefixKV.v) index a
row by head and word. A word can include a scale needed to interpret a
valid cell. Appending at the live index preserves all earlier rows.
After writing kept rows followed by rejected rows, clipping the live
length and restoring the side state from the cut gives the same live
words at every head as writing just the kept rows. The side state
hypothesis covers any indexer tail, recurrent state or other live
metadata. The model does not construct that snapshot.

A masked read yields no value outside the valid range. Every deterministic
fold over a common list of such reads, starting from the same accumulator,
gives equal answers. This covers a copy or scale calculation only when it
actually follows that interface. Unused bytes may differ. A counterexample
keeps a live code equal to 1 but changes its shared scale from 1 to 100.
Clipping the length alone leaves the wrong decoded value. This is a
counterexample to a prospective page-wide design, not a measured fault
in a particular quantizer.

## Which rows count toward the optimum?

[PublishedRows.lean](PublishedRows.lean) and [PublishedRows.v](PublishedRows.v)
use a **fixed** reference decision horizon $0\le t<T$ across policies.
With suffix rows, flag a row when its no-reset certificate fails. For
general fixed tests with an upward closed schedule family, flag it when
its minimum **reachable** code is positive and use the corresponding
paid time as the left endpoint. See the [two-row example](../row-audit/)
and [frontier algorithm](../scan/). A rejected draft,
a small observed margin under another policy, or an accidental token match
does not define that row. Before applying this reduction, prove that
certified feasibility is equivalent to hitting each failure interval
$[\ell_t,t]$. See the [row criterion](../../rows/ResetRows.lean) and
[interval reduction](../../proofs/PhotonIntervalPiercing.lean) for the
different hypotheses that can justify this step.

A packing witness contains $k$ ordered disjoint required intervals.
All earlier witness intervals end strictly before the next left endpoint.
Each covering plan pays at least once there, so induction gives a lower
bound of $k$ paid resets. A paid reset at zero costs one. The free baseline
costs zero. Any covering plan costing at most $k$ attains the lower bound.
The theorem applies the prefix theorem to the emitted window if it lies
within the horizon and every covered reference row is sound. The lower
bound concerns the entire common horizon. It cannot be inferred from one
shorter emitted prefix. It excludes elapsed time, weighted costs, arbitrary
block reloads, and uncertified policies.

### Constructing the matching witness

The optional corollary [GreedyPacking.lean](GreedyPacking.lean) and
[GreedyPacking.v](GreedyPacking.v) constructs both sides of the bound.
For each failed row assume only that its interval is nonempty.
At row $t$ keep a cursor equal to one plus the last point bought, or
zero if none has been bought. A previous point hits the interval exactly
when the cursor exceeds its left endpoint. If this fails on a required
row, buy $t$ and move the cursor to $t+1$. The newly witnessed interval
begins at or after the old cursor, strictly after all earlier witnesses
end. The number of pairwise disjoint witnesses is thus the number of
payments. The schedule hits every required interval. Applying
`PublishedRows.lower` proves minimality against all covering schedules.
In `PublishedRows.optimum` this supplies both the witness and its
attaining budget. The fixed row reduction and verifier soundness remain
separate obligations.

## Reproduce

Run `python -I -B run.py --report local-check.json` with Python 3.12,
Lean 4.36.0 and Coq 8.16.1. Choose a new output path. Use `--lean PATH`
for a local binary and `--coq-image IMAGE` for an already built
[offline image](../../independent/coq-build/Dockerfile). The runner
compiles each module in fresh scratch space, reimports it, checks the
declarations and runs `coqchk -silent -o`. The [receipt](verification.json)
covers 48 theorems and 36 named definitions or types per kernel.
The global axiom inventories are empty relative to the respective type
theories and the explicit hypotheses. Neither the CUDA binaries nor a
physical time model are part of the proof.

Pass `--with-greedy` to include the optional corollary. The
[extended receipt](verification-greedy.json) covers 58 theorems and
40 named definitions or types in each system, **including** the original
four modules.
