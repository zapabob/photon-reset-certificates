# Rank 16 and downstream routing

The two traces share a token prefix, input and weights. At one layer,
the second trace suppresses only the contribution at **routing rank 16**.
The common state, expert IDs, denominator and first fifteen terms stay
fixed. The denominator $D$ is $S_8$ for the correction or $S_{16}$ for
plain top-16. Renormalizing the first fifteen terms changes this
intervention. A scheduler can also reorder execution slots.

The [Lean](Route16.lean) and [Coq](Route16.v) proofs separate three
questions. Can one term reverse two coordinates? Do downstream
top-$k$ sets agree? Which greedy token wins at the output?

## A sharp local test

Let $g$ be the original lead of the first coordinate in numerator
units and $q$ the mass of the added term. Shift the coordinates of
that term by a common offset into $[0,w]$. The offset cancels from
the comparison. With the same positive denominator on both sides,
`uniformGap` proves over natural numbers

$$
  (\forall x,y \in [0,w],\quad yq < g+xq)\quad\Longleftrightarrow\quad wq < g.
$$

For the integer grid $[-2,2]$, $w=4$. Choosing $x=0,y=w$ after
the shift gives a tie at $g=4q$ and a reversal below this threshold.
Other pairs can still preserve the lead. The test compares fifteen
fixed terms with those same terms plus rank 16. Adding eight terms
or propagating the change through another layer needs a new bound.

## From the muted term to a greedy token

1. Choose a coordinate with maximal absolute state error $e_0$ and
   orient the two codes so $\mathrm{hi}=\mathrm{lo}+e_0$.
   In `deletionBound` the supplied balance after clearing $D$ is

   $$
   D\,\mathrm{hi} + s q v + r_f = D\,\mathrm{lo} + s q u + r_e .
   $$

   Here $u,v$ split the signed contribution into nonnegative parts,
   $s$ converts to state units, and the $r$ terms account for residual
   errors. Given $u\le B$ and $r_e\le D\delta$, the theorem yields
   $D e_0 \le s q B+D\delta$. The orientation, balance and maximum
   are inputs. With $D>0$ and $s q B + D\delta\le D R_0$,
   `seedBound` gives $e_0\le R_0$. One can round $R_0$ upward.

2. A stage is one selection among IDs $0,\ldots,n-1$. At stage $t$,
   the error budget in score units is $E_t=G_t R_t+\rho_t$.
   For each selected score $a$ and excluded score $b$, require
   $b+2E_t<a$. If $a\le a'+E_t$ and $b'\le b+E_t$ then
   $b'<a'$. This strict pairwise test is `pair` and `allPairs`.
   The new mask must have the same size and satisfy weak top-$k$
   ranking. `equalMask` proves that equal sizes and no opposing
   membership changes force the masks to agree. In `selected` the
   strict inequalities rule out those opposing changes. The proof
   allows ties within either side of the cut.

3. Stage zero is the first checkpoint **after** the edited layer.
   Its radius $R_0$ corresponds to the first downstream input bound.
   Any intervening operations must be included. For $0\le t<T$,
   `prefixBound` uses $R_{t+1}=L_tR_t+\tau_t$. The score bound in
   `Conditions.valid` uses the actual incoming error. It cannot
   assume agreement at the current stage. The reference gap in
   `Conditions.guard` is evaluated at $R_t$. Once `stageFixed`
   proves set equality, `Conditions.update` permits the corresponding
   transition bound. The proof propagates $e_t\le R_t$ by induction.

4. `throughOutput` combines the seed, all stage bounds, all selected
   sets and the final mask. For a singleton final mask this gives
   the same greedy token. `greedyToken` instead takes two in-range
   token IDs and proves any new maximizer equals the original winner
   under the strict gap against every competitor. `finalOrder`
   protects every originally strict pair when all such pairs have
   sufficient margin. It permits ties to split.

## Membership and denominator value

A fixed top-16 set permits internal permutations. With nested top-15
and top-16 masks for the same scores and tie rule, the set difference
identifies rank 16. `slotStable` preserves that difference if both
masks agree across traces. The nesting, intended sizes and mapping
to dispatched slots are separate obligations.

A strict protected gap across ranks 8 and 9 is sufficient to preserve
top-8 IDs. The maximum attainable sum $S_8$ can also be controlled
when those IDs change. `maxDrift` takes maximizing size-$k$ subsets
as witnesses, one per run. If each **mass** moves by at most $E$,
every size-$k$ sum changes by at most $kE$ and so does its maximum.
A logit bound needs a separate conversion to mass units. A changing
denominator needs a positive lower bound and a division error budget.

## Negative controls

| Theorem | Construction | Result |
| --- | --- | --- |
| `equalityTie` | Scores $(2,0)$ move to $(1,1)$ with $E=1$. | At the threshold equality permits a tie. |
| `staleRadiusFlip` | Gain 4 turns radius 1 into 4. The next scores $(8,2)$ move to $(4,6)$. | The original gap 6 clears the stale threshold 2 and misses the propagated threshold 8. |
| `dispatchFlip` | Slots execute zero-based ranks $15,0,1,\ldots,14$. The only nonzero terms are $(1,0)$ at rank index 0, $(5,0)$ at 14 and $(0,2)$ at 15. | Muting slot 0 gives $(6,0)$. Muting slot 15 gives $(1,2)$ and reverses the winner. |
| `downstreamFlip` | Top-16 scores are $2m+1$ and the seventeenth is zero for any natural $m$. The next router compares $(2De,De)$ before deletion and $(0,De)$ after it, with $D,e>0$. | Both decisions are strict. The first cut clears $2m$ and the second router flips. |

For the last example, choose sixteen tied unit masses, break the tie by
ID and take $D=16$ or $8$. A common shift of the two downstream
coordinates by $e$ and multiplication by $D$ turns the comparison of
$(e,0)$ versus $(-e,0)$ into the displayed integer test. The rank-16
term contributes numerator $2De$ to the first score. If the two
branches emit distinct one-hot logits, the final token flips too.
The formal witness checks the two cuts and the resulting top-1 IDs.
It does not evaluate a softmax kernel or an output head.

## Scope

Each proof uses its own system's inductive naturals. Choose units
consistently, shift scores by the same offset in both traces and
round bounds conservatively. Never shift masses before normalizing.
The hypotheses require independent bounds on computation, rounding
and all relevant state, including KV and recurrent state. A layer
with multiple routing sites needs a joint transition bound and a
check for each relevant cut. A generation needs fresh certificates
at each common prefix, including stopping. These proofs do not
establish equality of activations, bit patterns or stochastic samples.
No model quality or latency was measured here.

## Reproduction

With Python 3.12, Lean 4.36.0 and Coq 8.16.1 on PATH, run in this directory.

```sh
python -I -B run.py --report local-check.json
```

To use an existing [Coq image](../../../independent/coq-build/Dockerfile),
add `--coq-image IMAGE`. The container runs offline with image pulls
disabled, one CPU and a 512 MiB memory limit. `--lean PATH` selects
a Lean executable. `--scratch DIRECTORY` selects a parent for
temporary build files. The optional report path must be new.

The checker runs Lean with one job, trust level zero and warnings
as errors. For each system it checks all 27 theorem reports, then
reimports the compiled module to check the 27 theorems and 25
definitions or records. It verifies the `coqchk -o` context summary.
[The recorded run](verification.json) identifies the exact source
hashes and versions. An empty global axiom inventory is relative to
the kernel, its rules and the explicit hypotheses of each theorem.
