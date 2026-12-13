# Revision 1.3.0 review record

On 14 December 2026 the ChatGPT interface displayed **6 Pro**. The label
identifies the selected interface, with no claim about a backend build.
This file summarizes the questions, corrections and checks. It contains
no private conversation link, account identifier, prompts used for model
inference, or third-party weights. Earlier [Neon discussions](Neon-discussion-ja.md)
remain separate.

## First review

The review asked for failure cases in the interval reduction, verifier
agreement, mutable state rollback, static embeddings and device evidence.
The returned English supplement and Japanese audit were read alongside
the source. The downloaded archive had SHA-256
`f74c3eee4fbac3acf8f758e8bd70c4aad4f59c8544e53569adbc8e5450fdd6ab`.
The ZIP CRC and all 52 internal digests matched. The working package
contained third-party source snapshots and is excluded from redistribution.

* The VM reviewed source and receipts and ran finite Python checks. Its
  reported total includes the empty horizon. A separate local program
  reproduced the 5,913 families and 347,741 schedule pairs, including the
  optimum and a direct maximum-packing comparison.
* The transfer of a lower bound needs certified feasibility to imply
  hitting. Sufficiency alone can exhibit a feasible greedy policy while
  missing a cheaper feasible competitor. Both directions and the full
  choice of payment subsets are explicit in the manuscript.
* The VM did not recompile Lean or Coq for this revision, run a GPU,
  compare the external vectors, or establish an expert-count benefit.
  The release checks use the repository sources, the local Lean kernel
  and a separate offline Coq image.

## Second review

With the paired row and device results available, the follow-up asked
for a counterexample to inferring agreement from reduced embedding
error. The two-coordinate example in the paper gives smaller squared
error and a different winner. A uniform bound must cover the candidate
scores on all relevant states at a common history. The score translation
is an exact-arithmetic argument. Prior deviations must also enter the
next state bound.

The review also checked that the upward closure in the fixed-test
criterion concerns schedules, that the reachable minima are computed
after earlier decisions, and that different deterministic causal
functions can disagree. A discrepancy in invalidated physical history
does not prove a later read or rule one out. The paired diagnostic
retains its strict failure.

## Review of the four query bounds

A further exchange in the same displayed model challenged the
deterministic bounds for cost, endpoint recovery, recognition and
joint recognition and recovery. The model reported a finite
decision-tree calculation through four decisions. The repository
includes a separate local implementation and the actual local results.
We made explicit that the fixed bit on odd horizons is chosen before
the decision tree, and credited the classical Shi–Yao signed imbalance
criterion as presented in [Buhrman and de Wolf, Lemma 4](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf).
The particular triangular oracle and its four outputs are the subjects
of the claims. Priority for a general lower-bound technique is not claimed.

## What to check independently

The [scan proofs and programs](../../extensions/scan/) state the stronger
deterministic query results introduced during revision. The two kernels
cover the scan invariant and an upper bound with the diagonal charged.
The sharp results use additional mathematical arguments. A mismatch in
one of the finite decision-tree depths or a smaller worst-case tree
would challenge the corresponding claim. The checks are scoped to the
given membership interface and the stated inputs. Model feedback is
a source of candidate objections, never peer review.
