# Minimum-Reset Certificates for Greedy Decoding with Inexact State Restoration

**Ryo Minegishi** · Independent Researcher, Japan · [ORCID](https://orcid.org/0009-0007-1271-0690)

[Read the paper](paper/Minimum_Reset_Certificates.pdf) · [TeX](paper/main.tex) · [Archive and citation](https://doi.org/10.5281/zenodo.25164508) · [Release v1.3.0](https://github.com/zapabob/photon-reset-certificates/releases/tag/v1.3.0)

Given reference scores, how often must a decoder restore its state to certify the same greedy choices? If a restored state is safe, its residual is a lower bound on the incoming radius, and the test and transition are monotone in the required directions, waiting until the next uncertified decision minimizes the number of restorations on every prefix. At the same count it also minimizes the next incoming radius. The guarantee applies to policies certifying the same independent score intervals. It does not predict inference speed.

For fixed acceptance tests, a schedule family is representable by interval hits precisely when adding resets preserves feasibility. Sections 7 and 8 distinguish a test that works for every safe lower set on one row from the exact test using reachable choices across all rows. A two-decision trace separates minimum count from minimum next radius. See the [Lean row proof](rows/ResetRows.lean), [Coq proof](rows/ResetRows.v), and the [Lean](rows/Reachable.lean) and [Coq](rows/Reachable.v) reachability interfaces.

![Times 1 and 3 hit every required interval. The disjoint intervals from 0 to 1 and from 2 to 3 force at least two hits.](paper/piercing.png)

## What changed in 1.3.0

The [previous version](https://doi.org/10.5281/zenodo.25150207) established the fixed-test criterion. The revision separates four tasks on arbitrary binary last-reset tables with a safe diagonal. For N positive, computing the minimum cost takes N queries given the closure promise, and reporting all reachable minima takes 2N−1. Recognizing closure costs N(N+1)/2 minus the parity of N. Reporting all minima on success brings that cost to N(N+1)/2. These are deterministic worst cases in the [membership model](extensions/scan/). A decoder with structured state transitions may expose more information per operation.

* [Scan and decision trees](extensions/scan/) compare the algorithms with exact minimax depths through four decisions and all tables through five. The machine-checked walk counts known diagonal probes and gives 2N. The sharper query bounds have paper proofs.
* [Independent interval check](extensions/row-audit/) exhausts 5,913 suffix families, including the empty horizon, and 347,741 table–schedule pairs.
* [Speculative verification](extensions/speculative/) checks the emitted window, rollback hypotheses, strict causality and the matching disjoint-interval witness.
* [Embedding tables and causal history](extensions/engram/) report the frozen 32-row comparison. Lower row error cannot guarantee a preserved greedy token. The [four-stream proof](extensions/residual-mix/) isolates mixing before an additive write.
* [Device controls](extensions/stop-controls/) preserve a failed strict gate. Output IDs agreed in all 27 dependent comparisons. Two first logit rows and seven groups of state fingerprints differed.
* [Routing](extensions/rank16/), [the missing-test example](extensions/rank16/statistics/) and [finite error control](extensions/rank16/statistics/control/) are supplementary checks. They establish no gain in model quality or speed.

## Read the argument

1. [Recursive arithmetic](proofs/PhotonRecGenPeano.lean) defines order, addition and multiplication from zero and successor. The code works inside Lean's inductive type theory. It makes no claim to construct real analysis or the Lean kernel inside first-order Peano arithmetic.
2. [Squared-speed comparisons](proofs/PhotonGeometricPolicy.lean) and [partition sums](proofs/PhotonLengthTransport.lean) imply an integer distance bound. Section 15 supplies the premises from Riemannian data. Section 16 proves that compactness of individual path images cannot ensure a uniform gain. The differential comparisons, integration, choice of near minimizers and calibration of actual model distances are analytic obligations outside the arithmetic proof.
3. [Score boxes](proofs/PhotonRecGenRobust.lean) and the [trace diagnostic](proofs/PhotonRecGenTrace.lean) produce a first adverse comparison. A corner of the box need not be realizable by a decoder. One-sided deviations are sufficient to propagate a [common prefix](proofs/PhotonPrefixVM.lean).
4. [Scheduling](proofs/PhotonRecGenSchedule.lean) compares counts and radii together. [Interval piercing](proofs/PhotonIntervalPiercing.lean) proves that every required interval must contain a reset. The [combined theorem](proofs/PhotonMetricPiercing.lean) is `PhotonGeometricPolicy.metricPathAndPiercing`. Its assumptions are explicit. It does not certify every model or every sampler.
5. [Independent Coq proofs](independent/) establish the scalar comparison, prefix induction, schedule dominance, length bound and a separate interval argument. The [VM evidence guide](evidence/vm/README.md) identifies the exact inputs, counts and scope. The two encodings are not proven equivalent. [Seven small SMT queries](evidence/smt03/) check local implications.

6. [Ordered cuts and finite subcovers](foundations/lean/) and [real intervals in Coq](foundations/coq/README.md) address a separate question. One list of original indices covers every point of an interval. The reset problem selects points hitting finitely many integer intervals. The reproducer verifies the separate import graphs. The [cut congruence proofs](foundations/lean/CutRespect.lean) use mutual inclusion without quotienting the representatives. They do not implement a real field.
7. [A four-decision example](independent/ResetHole.v) checks all 16 schedules for each of two initial radii. One floor violation can give a hole in the permissible reset times or spoil an already safe baseline.

A counterexample explains why reset safety alone does not suffice. At the last decision, resets at 0 or 2 pass, but a reset at 1 fails. Replacing this set by its interval hull gives a false positive.

![Violation of the floor condition makes waiting cost two resets, while one early reset suffices.](paper/reset_floor.png)

## Reproduce

Use a writable clean checkout of tag `v1.3.0` or extract `Minimum_Reset_Evidence.zip` into a new directory. Keep original line endings and use Python 3.12 with assertions enabled. The offline checks need no model, network, GPU or private data. Decoding the sampled embedding vectors again requires the public byte ranges or a verified local cache.

```sh
python -I -B reproduce.py
python -I -B reproduce.py --lean lean --coq
```

The first command checks the manifest, source identities, 150 timing pairs, bounds, the partial score log and the exact finite enumerations. The second also compiles the proofs, audits individual declarations, executes the imported Lean functions on the declared domains and runs Coq. Select either `--lean /path/to/lean` or `--coq` separately. The `--quick` option skips the standalone Python enumeration only. Output builds use temporary directories. The [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) is 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Coq is 8.16.1 with `coqc` and `coqchk` on PATH. A [Debian recipe](independent/coq-build/Dockerfile) is included. Its base image is pinned but the Debian package index can change. Check the tool version before comparing logs.

To include the two independent satisfiability solvers, use a fresh Python 3.12 virtual environment.

```sh
python -m pip install z3-solver==4.15.1.0 cvc5==1.5.0
python -I -B reproduce.py --quick --smt
```

Build the paper with three passes of pdfLaTeX in `paper/` or run `tectonic --untrusted main.tex`. All three PNGs are supplied. Regenerating the graphics is optional. The [intervals](piercing_figure/README.md), [counterexample](figure/README.md) and [embedding diagram](extensions/engram/figure/README.md) include Manim sources, numerical checks and rendering records. Fonts, TeX distributions and PDF metadata can change binary output. Compare the archived PDF against the manifest to check its identity.

## What should match

| Evidence | Expected result |
| --- | --- |
| [Windows audit](evidence/windows/report.json) and [VM evidence](evidence/vm/) | 21 Lean modules and 180 distinct empty axiom reports, including 14 independent causal-mask results |
| [Coq replay](independent/) | 26 + 15 + 17 closed reports and 6 more for the four-decision example, all kernel checked |
| [Ordered covers](evidence/topology-lean/report.json) | 28 empty global axiom reports. The comparison construction has an explicit excluded-middle argument. The positive supremum principle on a nontrivial order with the specified split already implies excluded middle. |
| [Coq real interval](foundations/coq/README.md) | 6 reports, with four distinct global assumptions across the file. The positive results have all four. |
| [Fixed-domain plan](analysis/deterministic_plan.md) | 465 reference rows, 28,393 reference traces and 31,176 qualifying scheduling instances |
| [Imported Lean comparison](crosscheck/README.md) | 60,036 matching records, including two extra control records |
| [Interval comparison](piercing_check/README.md) | 39,320 intervals. All 249,408 action words agree on feasibility and hitting, with 150,379 passing |
| [SMT](evidence/smt03/report.json) | Both solvers report SAT twice and UNSAT five times |
| [Replay](recgen_control/PROTOCOL.md) | 28,431 trajectories, 85,293 updates, both negative controls, six periods and five paired comparisons |
| [Fixed and universal tests](evidence/rows/report.json) | Eight additional Lean results in two modules. Six additional closed Coq results in two files. Concrete finite-set realization is explained in the paper |
| [Reference scores](strata/public/README.md) | 24 dependent positions from three completed prompts. Prompt four reached the timeout. No further prompts were sent |

The additional imported-definition and interval comparisons are post hoc deterministic checks. No inferential test is assigned to exhaustive counts. Timing analysis uses two-sided exact paired sign tests with Holm adjustment and pointwise rank intervals. Reanalyzing the saved observations is deterministic. New elapsed times will vary. The pilot files `results.csv` and `timings.csv` do not enter the confirmatory tests.

The optional live Strata collector is specific to a Windows setup with C and H drives and a local service. The public log contains score pairs and admission labels. The offline calculation uses saved rows before the timeout. It cannot recover discarded bytes or validate language quality, path equality, real gains, or approximation errors. Model weights, private settings, conversations and voice assets are excluded.

## Recheck the revision

Run the following in the repository root. The last command rebuilds all eight groups with both kernels. Add `--coq-image IMAGE` to select a local image. The same commands work in an extracted evidence archive.

~~~sh
python -I -B extensions/verify_extensions.py --manifest
python -I -B extensions/row-audit/check.py
python -I -B extensions/scan/scan.py
python -I -B extensions/scan/oracle.py
python -I -B extensions/stop-controls/check.py
python -I -B extensions/verify_extensions.py --manifest --lean lean
~~~

The eight groups contain 225 Lean and 221 Coq theorems, including auxiliary results, and 133 definitions per system. Their checked global axiom sets are empty. Explicit hypotheses remain. The original real-analysis development retains the stated assumptions. [Audit notes](evidence/discussion/Revision-1.3.md) distinguish the local kernel runs, independent checks and model critiques. The four published assets are built by `release_assets.py OUTPUT` and checked by `verify_release.py OUTPUT`. Use the release tag that matches the files.

## Provenance and licenses

This is a standalone preprint and reproducibility package. The [earlier paper](https://doi.org/10.5281/zenodo.25092667) is cited for background. Its 169-claim inventory is separate. The [periodic replay sources and records](https://github.com/zapabob/Strata/tree/07fa56ae7079e966c5b0d56990f872c893feaee9/tests/hyper_photon/recgen_control) were preserved from Strata. The reference server reported native engine 0.1.79. That version string does not identify its binary with the repository commit. ChatGPT Pro and OpenAI Codex assisted with the manuscript, proofs, figures, experiments and checks. The [Japanese mathematical exchange](evidence/discussion/Neon-discussion-ja.md) preserves the five prompts and replies from Gemini 4 Neon (Medium), selected as `gemini-4-neon-medium` via agy. Six further replies from Gemini Neon via the web interface are recorded separately in the same file. The initial XHigh request timed out without a reply. Section 16 fixes the endpoints and makes the length tolerance tend to zero. The uniform bound is a separate hypothesis. This exchange records model-assisted criticism, including errors corrected in follow-up discussion. It is not peer review.

Copyright 2026 Ryo Minegishi. Text, figures and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original proof and program sources are licensed under the [MIT license](LICENSE_CODE_MIT.txt). Third-party tools and references retain their own terms.
