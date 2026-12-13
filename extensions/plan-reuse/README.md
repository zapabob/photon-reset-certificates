# When Can an Optimal Placement Plan Be Reused?

Ryo Minegishi · Technical supplement · Revision 1 · 13 December 2026

[Read the four-page PDF](Optimal_Placement_Reuse.pdf) · [Manuscript](supplement.md) · [BibTeX](CITATION.bib)

The [archived paper](https://doi.org/10.5281/zenodo.25150207) studies a decoder's
reset decisions. This separately versioned supplement concerns reuse of an
optimal item placement. Its source, proofs and exhaustive counts are outside
the v1.2.0 archive. The DOI belongs to that earlier paper. Cite this revision
and record the checkout commit when citing the executable evidence.

## Decision rule and limits

* An old certificate binds the ordered IDs, action and optimum. Transfer the
  certificate when the IDs and action semantics match, the feasible sets are
  identical, and every feasible action retains its score. The cost of
  checking those conditions is outside the result.
* If feasible choices shrink and the retained action loses no ground to any
  remaining rival, reuse the action with its **new** score.
* For arbitrary independent closed intervals of current scores, a fixed
  feasible choice always maximizes the score exactly when its lower endpoint
  meets or exceeds every rival's upper endpoint. Ties are valid. An actual
  correlated family can exclude the adverse corner.
* When previous evidence is untrusted, recompute current feasibility and
  check attainment of a justified upper bound. A lookup key alone supplies
  neither fact. The counterexamples use a deliberately weak count key.
  No cryptographic collision or file authentication claim is made.

The proofs in [Lean](Reuse.lean) and [Coq](Reuse.v) import the
[placement model](../placement/). Its candidate carries the tier list and
four aggregates. The `Place` relation checks those aggregates against the
items. Distinct ordered labels must be aligned with the item list. The
meaning of the labels and their binding to actual files are external
obligations. A change in those meanings invalidates a comparison of
labels alone.

The formal scope excludes the cache implementation, any model benchmark,
hardware latency and inference equivalence. See the separate
[residency result](../kv-residency/) for preservation of selected encoded cells.

## Rebuild the proofs

In this directory use Python 3.12, Lean 4.36.0 and Coq 8.16.1. The runner
copies only the two proof pairs into a new temporary directory, compiles the
placement dependency before the reuse module and audits both modules.

```sh
python -B -I run.py --lean /path/to/lean
```

For an existing [local Coq image](../../independent/coq-build/Dockerfile)
append `--coq-image photon-coq:local`. The image uses one CPU, 512 MiB and
no network. The tested run passed `coqchk` for both modules. In each system
the 14 placement declarations and 12 reuse declarations reported no global
axiom dependencies. The explicit hypotheses remain part of each theorem.
In particular, the interval result takes decidability of equality with
the chosen action as an argument.

## Repeat the finite checks

```sh
python -B -I falsify.py
```

The enumerator exits with an error on a disagreement. No random choices,
models, prompts or measurements enter the checks. Counts include repeated
instances of a score vector when it occurs in more than one box.

| Domain | Expected counts |
| --- | --- |
| Two choices and fixed item labels | 2,592 comparisons, 288 with matching domains and feasible scores, 320 meeting the restricted transfer test |
| Feasibility and score of the candidate unchanged | 26 cases where a previous maximizing candidate remains feasible at its old value and loses |
| Three choices and all intervals inside 0 through 3 | 1,000 boxes, 8,000 vectors with multiplicity, 203 robust boxes including 146 boundary ties, 797 adverse corners |

These are exhaustive checks of small domains against mathematical claims.
They are independent of the proof kernels and do not estimate a population frequency.

## Rebuild the PDF

With Python 3.12.10 and ReportLab 4.4.4 installed, give a fresh output path.

```sh
python -B -I build_pdf.py copy.pdf
python -B -I -c "from pathlib import Path as P; print(P('copy.pdf').read_bytes() == P('Optimal_Placement_Reuse.pdf').read_bytes())"
```

Two builds in the same environment matched byte for byte. The SHA-256
digest is `ac599c78d2cbb58323f95d2fcebbaae26fcebd6112ba828f65dc97329fea90ec`.
The fixed PDF metadata timestamp is ReportLab's reproducible-build default.
The date on the pages identifies this revision.

The manuscript is licensed under CC BY 4.0. Original proof and program
sources use the repository's MIT license.
