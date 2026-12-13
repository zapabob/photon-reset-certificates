# A finite subcover of a closed real interval in Coq 8.16.1

`RealIntervalCover.v` proves `RealCover.finite_subcover` for an arbitrary
index type and a family of open subsets of the real line. Openness means
each member contains a two-sided open interval about each of its points.
The specialization `RealCover.open_interval_subcover` takes endpoint
functions directly. Both allow a = b. The conclusion exhibits a list of
original indices under an existential in Prop. Repetitions are harmless.
This provides an existence theorem without an executable selection rule.

Take the supremum s of endpoints x in [a,b] for which [a,x] has a finite
subcover. A single index supplies the initial segment [a,a]. Choose an open
neighborhood (l,r) of s inside one covering set. If no finite list covers
[a,b], then l must already bound all reachable endpoints. Indeed, from
any reachable x > l append that one index. If b < r this reaches b.
Otherwise it reaches the midpoint of s and r, strictly beyond s. Both
alternatives contradict the assumptions. This proves double negation.
The final positive statement uses classical double-negation elimination.

## What the installed library implements

Paths and line numbers below refer to the `theories` directory under
`coqc -where` in the recorded Debian image. See [source fingerprints](LibrarySources.sha256).

- `Numbers/BinNums.v` lines 21–24 and 68–71 define binary positive integers
  and signed Z by zero or a positive or negative magnitude.
- `QArith/QArith_base.v` lines 20 and 45–46 give a Z numerator and positive
  denominator. Rational equality and order use cross products.
- `Reals/ClassicalDedekindReals.v` lines 116–122 and 202–203 define DReal as
  a Boolean lower cut on Q with nontriviality and openness conditions.
  `Reals/Rdefinitions.v` lines 37–80 seal this implementation behind the
  public real interface. Its operations and order use representatives in
  CReal. `Reals/Cauchy/ConstructiveCauchyReals.v` lines 53–71 define these
  as Z-indexed rational sequences with a dyadic Cauchy condition and bound.
- `Reals/Raxioms.v` lines 434–464 prove completeness using
  `CR_sig_lub` on Cauchy representatives with `sig_forall_dec` and
  `sig_not_dec`, then transport the result back to R.
  The standard-library theorem supplies a supremum of each inhabited
  bounded real predicate. No existing compactness theorem is used.

## Assumption audit

| Key | Coq declaration | Meaning |
| --- | --- | --- |
| F | `FunctionalExtensionality.functional_extensionality_dep` | Pointwise equal dependent functions are equal. |
| L | `ClassicalDedekindReals.sig_forall_dec` | A decidable predicate on naturals has either a counterexample or a proof for every natural. |
| W | `ClassicalDedekindReals.sig_not_dec` | For every proposition P, decide between ¬¬P and ¬P. |
| C | `Classical_Prop.classic` | For every proposition P, P or ¬P. |

F is declared in `Logic/FunctionalExtensionality.v` line 32, L and W in
`Reals/ClassicalDedekindReals.v` lines 108–113 and C in
`Logic/Classical_Prop.v` line 22. The latter file derives NNPP at lines 24–28.

| Audited declarations | Dependencies |
| --- | --- |
| `R` as a type | none |
| `Rlt`, `RealCover.singleton` | L |
| `Rtotal_order`, `RealCover.between`, `RealCover.extend` | F, L |
| `completeness`, `RealCover.finite_subcover_nn` | F, L, W |
| `Classical_Prop.NNPP` | C |
| `RealCover.finite_subcover`, `RealCover.open_interval_subcover` | F, L, W, C |

The module adds no axiom. Kernel acceptance checks the proofs relative to
these dependencies. The four declarations remain distinct in the reports
even where one principle could be derived from a stronger one.

## Reproduction

Run `coqc -q RealIntervalCover.v`, `coqchk RealIntervalCover` and
`coqc -q LibraryAudit.v` in this directory. See [the compiler log](coqc02.log),
[the kernel log](coqchk02.log), [the independent assumption queries](libraryaudit.log)
and [the replay record](REPLAY.log). The run used Coq 8.16.1, OCaml 4.13.1,
one CPU, 512 MiB of container memory, a read-only container root filesystem
and no container network.
