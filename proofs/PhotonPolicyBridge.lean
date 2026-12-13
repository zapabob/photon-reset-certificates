import PhotonPrefixVM
import PhotonRecGenPolicy
import PhotonPolicyArithmetic

/-!
Connection of the executable score-box reset policy to an actual greedy trace.

The policy acts BEFORE token t.  Its input radius is run.radius; the radius
used for decision t is the value AFTER that optional reset.  The preceding
finite-prefix theorem already treats a reset at t as before token t for t>0;
its initial envelope is here set to the post-reset radius at zero.

No strict margin and no token agreement is a field of the coupling record.
Margins are derived from policy certification by robustIff, then passed to
the previously checked finiteGreedyPath.  Multiplication argument order is
reconciled constructively using the supplied recursive Peano operations.
-/

namespace PhotonPolicyBridge

open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPrefixVM.Arithmetic (Lt)
open PhotonRecGenPolicy (Problem)
open PhotonRecGenSchedule (Policy)

def preRadius (x : Problem) (q : Policy) (r0 t : Nat) : Nat :=
  (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model x) q r0 t).radius

def resetAt (x : Problem) (q : Policy) (r0 t : Nat) : Bool :=
  q t (preRadius x q r0 t)

def decisionRadius (x : Problem) (q : Policy) (r0 t : Nat) : Nat :=
  PhotonRecGenPolicy.radius x q r0 t

/-- Arrival radius at t+1 follows the update of the decision radius at t. -/
theorem preRadiusStep (x : Problem) (q : Policy) (r0 t : Nat) :
    preRadius x q r0 (succ t) =
      add (mul (decisionRadius x q r0 t) (x.L t)) (x.δ t) := rfl

#print axioms preRadiusStep

theorem decisionOrdinary (x : Problem) (q : Policy) (r0 t : Nat)
    (h : resetAt x q r0 (succ t) = false) :
    decisionRadius x q r0 (succ t) =
      add (mul (decisionRadius x q r0 t) (x.L t)) (x.δ t) := by
  change (match resetAt x q r0 (succ t) with
    | false => preRadius x q r0 (succ t)
    | true => x.η (succ t)) = _
  rw [h]
  exact preRadiusStep x q r0 t

#print axioms decisionOrdinary

theorem decisionRestored (x : Problem) (q : Policy) (r0 t : Nat)
    (h : resetAt x q r0 t = true) :
    decisionRadius x q r0 t = x.η t := by
  change (match resetAt x q r0 t with
    | false => preRadius x q r0 t
    | true => x.η t) = _
  rw [h]

#print axioms decisionRestored

/-- Scalar errors before and after the possible pre-decision restoration
are distinguished.  The score tables are the actual tables along the two
selected trajectories; assumptions about them are common-prefix conditional. -/
structure Trajectory where
  reference : Nat → Nat
  approximate : Nat → Nat
  candidates : Nat → Nat → Prop
  score : Nat → Nat → Nat
  approxScore : Nat → Nat → Nat
  error : Nat → Nat
  arrivalError : Nat → Nat

def CommonPast (a : Trajectory) (n : Nat) : Prop :=
  ∀ i, Lt i n → a.reference i = a.approximate i

def boundaryEta (x : Problem) (q : Policy) (r0 : Nat) : Nat → Nat
  | zero => decisionRadius x q r0 zero
  | succ t => x.η (succ t)

def asPrefixData (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) : PhotonPrefixVM.Data Nat where
  horizon := T
  reference := a.reference
  approximate := a.approximate
  candidates := a.candidates
  score := a.score
  approxScore := a.approxScore
  error := a.error
  stateGain := x.L
  localError := x.δ
  scoreGain := x.g
  eta := boundaryEta x q r0
  reset := resetAt x q r0

theorem prefixMeaning (x : Problem) (q : Policy) (r0 T n : Nat)
    (a : Trajectory) :
    PhotonPrefixVM.Prefix (asPrefixData x q r0 T a) n ↔ CommonPast a n :=
  Iff.rfl

#print axioms prefixMeaning

/-- Exact phase alignment, including a reset before the first decision. -/
theorem envelopeMatchesRadius (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (n : Nat) :
    PhotonPrefixVM.envelope (asPrefixData x q r0 T a) n =
      decisionRadius x q r0 n := by
  induction n with
  | zero => rfl
  | succ t ih =>
    cases h : resetAt x q r0 (succ t) with
    | false =>
      rw [PhotonPrefixVM.envelopeOrdinary (asPrefixData x q r0 T a) t h, ih,
        decisionOrdinary x q r0 t h]
      exact congrArg (fun z => add z (x.δ t))
        (Arithmetic.mulComm (x.L t) (decisionRadius x q r0 t))
    | true =>
      exact (PhotonPrefixVM.envelopeReset (asPrefixData x q r0 T a) t h).trans
        (decisionRestored x q r0 (succ t) h).symm

#print axioms envelopeMatchesRadius

theorem scoreBudgetMatches (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (t : Nat) :
    PhotonPrefixVM.scoreBudget (asPrefixData x q r0 T a) t =
      mul (decisionRadius x q r0 t) (x.g t) := by
  change mul (x.g t) (PhotonPrefixVM.envelope (asPrefixData x q r0 T a) t) = _
  rw [envelopeMatchesRadius]
  exact Arithmetic.mulComm _ _

#print axioms scoreBudgetMatches

/-- Application obligations, with NO margin or next-token equality field.
The finite list need only cover the scores of all actual eligible rivals;
duplicates are harmless.  Actual argmax is over the same candidate predicate.
The update and post-update restoration clauses require agreement through
the current decision, and can only be used after that agreement is proved. -/
structure Coupling (x : Problem) (q : Policy) (r0 T : Nat) (a : Trajectory) : Prop where
  initial : Le (a.error zero) (decisionRadius x q r0 zero)
  referenceMember : ∀ t, Lt t T → CommonPast a t →
    a.candidates t (a.reference t)
  approximateMember : ∀ t, Lt t T → CommonPast a t →
    a.candidates t (a.approximate t)
  argmax : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j →
      Le (a.approxScore t j) (a.approxScore t (a.approximate t))
  winnerCalibration : ∀ t, Lt t T → CommonPast a t →
    a.score t (a.reference t) = x.u t
  rivalCoverage : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j → j ≠ a.reference t →
      ∃ k, Lt k (x.n t) ∧ a.score t j = x.v t k
  winnerScoreLower : ∀ t, Lt t T → CommonPast a t →
    Le (a.score t (a.reference t))
      (add (a.approxScore t (a.reference t)) (mul (a.error t) (x.g t)))
  rivalScoreUpper : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j → j ≠ a.reference t →
      Le (a.approxScore t j) (add (a.score t j) (mul (a.error t) (x.g t)))
  updateError : ∀ t, Lt t T → CommonPast a (succ t) →
    Le (a.arrivalError (succ t)) (add (mul (a.error t) (x.L t)) (x.δ t))
  noResetResidual : ∀ t, Lt t T → CommonPast a (succ t) →
    resetAt x q r0 (succ t) = false →
      Le (a.error (succ t)) (a.arrivalError (succ t))
  restorationResidual : ∀ t, Lt t T → CommonPast a (succ t) →
    resetAt x q r0 (succ t) = true →
      Le (a.error (succ t)) (x.η (succ t))

/-- The strict margin is a conclusion of full-box certification plus score
calibration and competitor coverage, not a premise of Coupling. -/
theorem marginFromCertification (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (h : Coupling x q r0 T a)
    (certified : PhotonRecGenPolicy.Certified x q r0 T)
    (t : Nat) (ht : Lt t T) (hp : CommonPast a t)
    (j : Nat) (hj : a.candidates t j) (hne : j ≠ a.reference t) :
    Lt (add (a.score t j)
      (add (mul (decisionRadius x q r0 t) (x.g t))
        (mul (decisionRadius x q r0 t) (x.g t))))
      (a.score t (a.reference t)) := by
  obtain ⟨k, hk, scoresEqual⟩ := h.rivalCoverage t ht hp j hj hne
  have gap := (PhotonRecGenRobust.robustIff (x.u t) (x.v t) (x.n t)
    (mul (decisionRadius x q r0 t) (x.g t))).mp (certified t ht) k hk
  rw [scoresEqual, h.winnerCalibration t ht hp]
  exact gap

#print axioms marginFromCertification

/-- Construct all premises of the earlier finite-prefix theorem from
policy certification and the actual-trajectory coupling obligations. -/
theorem certifiedPrefixAssumptions (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (h : Coupling x q r0 T a)
    (certified : PhotonRecGenPolicy.Certified x q r0 T) :
    PhotonPrefixVM.Assumptions (asPrefixData x q r0 T a) := by
  refine {
    initial := h.initial
    referenceMember := h.referenceMember
    approximateMember := h.approximateMember
    approximateArgmax := h.argmax
    winnerScoreLower := ?_
    rivalScoreUpper := ?_
    strictMargin := ?_
    ordinaryPropagation := ?_
    restoredError := h.restorationResidual
  }
  · intro t ht hp
    change Le (a.score t (a.reference t))
      (add (a.approxScore t (a.reference t)) (mul (x.g t) (a.error t)))
    rw [Arithmetic.mulComm (x.g t) (a.error t)]
    exact h.winnerScoreLower t ht hp
  · intro t ht hp j hj hne
    change Le (a.approxScore t j) (add (a.score t j) (mul (x.g t) (a.error t)))
    rw [Arithmetic.mulComm (x.g t) (a.error t)]
    exact h.rivalScoreUpper t ht hp j hj hne
  · intro t ht hp j hj hne
    change Lt (add (a.score t j)
      (add (PhotonPrefixVM.scoreBudget (asPrefixData x q r0 T a) t)
        (PhotonPrefixVM.scoreBudget (asPrefixData x q r0 T a) t)))
      (a.score t (a.reference t))
    rw [scoreBudgetMatches]
    exact marginFromCertification x q r0 T a h certified t ht hp j hj hne
  · intro t ht hp ordinary
    change Le (a.error (succ t)) (add (mul (x.L t) (a.error t)) (x.δ t))
    rw [Arithmetic.mulComm (x.L t) (a.error t)]
    exact leTrans (h.noResetResidual t ht hp ordinary) (h.updateError t ht hp)

#print axioms certifiedPrefixAssumptions

/-- Connection for any certified dynamic policy, not just a fixed schedule.
The actual multi-step trace is proved by the earlier simultaneous induction. -/
theorem certifiedFinitePath (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (h : Coupling x q r0 T a)
    (certified : PhotonRecGenPolicy.Certified x q r0 T) :
    ∀ n, Le n T → CommonPast a n ∧ Le (a.error n) (decisionRadius x q r0 n) := by
  intro n hn
  have proved := PhotonPrefixVM.finiteGreedyPath (asPrefixData x q r0 T a)
    (certifiedPrefixAssumptions x q r0 T a h certified) n hn
  have bound := proved.2
  rw [envelopeMatchesRadius] at bound
  exact ⟨proved.1, bound⟩

#print axioms certifiedFinitePath

theorem feasibleFinitePath (x : Problem) (q : Policy) (r0 T : Nat)
    (a : Trajectory) (h : Coupling x q r0 T a)
    (feasible : PhotonRecGenSchedule.Feasible (PhotonRecGenPolicy.model x) q r0 T) :
    ∀ n, Le n T → CommonPast a n ∧ Le (a.error n) (decisionRadius x q r0 n) :=
  certifiedFinitePath x q r0 T a h ((PhotonRecGenPolicy.feasibleIff x q r0 T).mp feasible)

#print axioms feasibleFinitePath

/-- Main policy-to-trajectory theorem.  Minimality is among policies robust
for the SAME full score boxes.  It is not minimality among every policy that
happens to preserve one actual model trace.  The count after n steps charges
resets before decisions 0,...,n-1; decisionRadius n is after a possible reset
at n, which is not yet included in that count. -/
theorem greedyRealizesOptimalPath (x : Problem) (r0 T : Nat) (a : Trajectory)
    (safe : PhotonRecGenPolicy.SafeResets x)
    (floor : PhotonRecGenPolicy.FloorStep x)
    (start : Le (x.η zero) r0)
    (h : Coupling x (PhotonRecGenPolicy.policy x) r0 T a) :
    PhotonRecGenPolicy.Certified x (PhotonRecGenPolicy.policy x) r0 T ∧
    (∀ n, Le n T → CommonPast a n ∧
      Le (a.error n) (decisionRadius x (PhotonRecGenPolicy.policy x) r0 n)) ∧
    (∀ q, PhotonRecGenPolicy.Certified x q r0 T → ∀ n, Le n T →
      PhotonRecGenSchedule.Dominates
        (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model x)
          (PhotonRecGenPolicy.policy x) r0 n)
        (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model x) q r0 n)) := by
  have optimal := PhotonRecGenPolicy.robustOptimal safe floor start T
  exact ⟨optimal.1,
    certifiedFinitePath x (PhotonRecGenPolicy.policy x) r0 T a h optimal.1,
    optimal.2⟩

#print axioms greedyRealizesOptimalPath

/-- A Boolean reset-safety check can supply the semantic reset-box law. -/
theorem greedyPathOfChecks (x : Problem) (r0 T : Nat) (a : Trajectory)
    (checks : ∀ t, (PhotonRecGenPolicy.model x).safe t (x.η t) = true)
    (floor : PhotonRecGenPolicy.FloorStep x)
    (start : Le (x.η zero) r0)
    (h : Coupling x (PhotonRecGenPolicy.policy x) r0 T a) :
    ∀ n, Le n T → CommonPast a n ∧
      Le (a.error n) (decisionRadius x (PhotonRecGenPolicy.policy x) r0 n) := by
  have safe : PhotonRecGenPolicy.SafeResets x :=
    fun t => (PhotonRecGenPolicy.safeIff x t (x.η t)).mp (checks t)
  exact (greedyRealizesOptimalPath x r0 T a safe floor start h).2.1

#print axioms greedyPathOfChecks

theorem everyActualDecision (x : Problem) (r0 T : Nat) (a : Trajectory)
    (safe : PhotonRecGenPolicy.SafeResets x)
    (floor : PhotonRecGenPolicy.FloorStep x)
    (start : Le (x.η zero) r0)
    (h : Coupling x (PhotonRecGenPolicy.policy x) r0 T a) :
    ∀ t, Lt t T → a.reference t = a.approximate t :=
  ((greedyRealizesOptimalPath x r0 T a safe floor start h).2.1 T (leRefl T)).1

#print axioms everyActualDecision

end PhotonPolicyBridge
