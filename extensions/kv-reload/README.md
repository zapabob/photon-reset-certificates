# Selective KV reload certificates for one greedy decision

This research note extends the [archived paper](https://doi.org/10.5281/zenodo.25150207).
It is separate from the published v1.2.0 files. The original problem chooses
reset **times** along a sequence. Here a plan chooses a **subset of blocks**
at one fixed prefix. A subset need not be an interval. The right-endpoint
greedy proof supplies no optimality claim for this new problem.

## What a certificate needs

Choose one exact reference implementation, prefix, score transform and
eligible vocabulary. Use a common positive denominator and a common shift
to represent finite signed scores by natural numbers. A shift leaves the
rank unchanged. Round error bounds upwards and margin lower bounds downwards.
Any conversion error must be included. Both developments use induction on
the proof assistant's natural numbers. The audit checks global axiom
dependencies within each kernel.

For a finite plan list, write $a_i$ and $r_i$ for bounds before and after
reloading block $i$. For plan $P$ define

$$
 B(P)=b+\sum_{i\notin P}a_i+\sum_{i\in P}r_i,
 \qquad C(P)=\sum_{i\in P}c_i.
$$

The bounds must be in **score units**. For every plan and every eligible
token, a sequence of intermediate scores starts within $b$ of the reference
and ends at the plan's score. Its step at block $i$ must have absolute change
at most the assigned bound, even with earlier replacements already applied.
This condition covers interactions along that path. Measuring separate KV
norms or perturbing each block in isolation does not establish it.

1. By the triangle inequality and induction, every score differs from the
   reference by at most $B(P)$.
2. For a selected plan, let $d$ lower-bound its recomputed winner's lead
   over every other token. If $2B(P)<d$, the reference has the same unique
   winner. This also applies to a successful initial preview.
3. If the **same** $d$ is valid for every plan under consideration, a finite
   search either establishes that none pass or selects a least-cost passing
   plan. This is minimum cost within the given threshold certificate.
   It makes no statement about actual latency, later tokens, or all plans
   that happen to agree.

With integer scores the required reduction is at least
$B(\varnothing)-\lfloor(d-1)/2\rfloor$. For $d=0$ no plan passes.
For $d>0$ and nonnegative savings $a_i-r_i$, variable read sizes give a
covering knapsack problem. The [Strata prototype](https://github.com/zapabob/Strata/tree/22e7a388eb1058894300f117ac5f8fc0c76e866a/research/certified-kv)
tests a dynamic program against enumeration. Its online path uses the
preview margin as a planning hint, then rechecks the selected plan.
Both kernels verify the mathematical certificate. Coq additionally verifies
a linear scan over an explicit finite list. Neither kernel verifies the
Python optimizer, GPU kernels or the production of valid model-specific bounds.

## Counterexamples

At equality $d=2B$, a tie or strict agreement is possible. Two individual
error tests can pass while their sum admits a reversal. Most importantly,
take reference scores $(1,2)$, preview $(4,0)$ with radius 3 and restored
scores $(2,1)$ with radius 1. Keeping the old gap 4 would incorrectly
certify the restored winner. The actual gap 1 fails. The caller must fall
back to the reference or refine again before committing state.

## Rebuild

From the repository root, use Lean 4.36.0 and Coq 8.16.1 with `coqchk`.
The script checks ten declarations in each language and their printed
assumptions. Both [Lean](KVReload.lean) and [Coq](KVReload.v) report no
global axioms for these declarations. The inequalities about intermediate
scores and margins are explicit hypotheses.

```sh
python -B -I extensions/kv-reload/run.py --lean /path/to/lean
```

If Coq is provided by Docker, use the existing build recipe and a local image.

```sh
docker build -t photon-coq:local independent/coq-build
python -B -I extensions/kv-reload/run.py --lean /path/to/lean --coq-image photon-coq:local
```

The [release checks](../../ARCHIVE.md) still apply to the tagged archive.
The text of this note is CC BY 4.0. Original proof and script sources are MIT.
