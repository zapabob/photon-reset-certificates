import PhotonPolicyBridge

/-!
A constructive multi-decision witness for the policy-to-trajectory bridge.

The arrival radius is two, so the executable policy resets before token zero
and again before every later token.  Each reset leaves actual error one.
The next update has arrival error two.  Reference scores are three and zero;
approximate scores are two and one.  Thus both adverse deviations attain
their bound.  This is a mathematical consistency/phase witness, not an LLM
measurement or a hypothesis that real model constants have these values.
-/

namespace PhotonPolicyBridge.Example

open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPrefixVM.Arithmetic (Lt)

def one : Nat := succ zero
def two : Nat := succ one
def three : Nat := succ two

def problem : PhotonRecGenPolicy.Problem where
  u := fun _ => three
  v := fun _ _ => zero
  n := fun _ => one
  g := fun _ => one
  L := fun _ => one
  δ := fun _ => one
  η := fun _ => one

def controller : PhotonRecGenSchedule.Policy := PhotonRecGenPolicy.policy problem

def trajectory : Trajectory where
  reference := fun _ => zero
  approximate := fun _ => zero
  candidates := fun _ j => j = zero ∨ j = one
  score := fun _ j => match j with
    | zero => three
    | succ _ => zero
  approxScore := fun _ j => match j with
    | zero => two
    | succ _ => one
  error := fun _ => one
  arrivalError := fun _ => two

theorem preRadiusTwo (t : Nat) : preRadius problem controller two t = two := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have reset : resetAt problem controller two t = true := by
      unfold resetAt
      rw [ih]
      rfl
    rw [preRadiusStep, decisionRestored problem controller two t reset]
    rfl

#print axioms preRadiusTwo

theorem resetEveryDecision (t : Nat) : resetAt problem controller two t = true := by
  unfold resetAt
  rw [preRadiusTwo]
  rfl

#print axioms resetEveryDecision

theorem decisionRadiusOne (t : Nat) : decisionRadius problem controller two t = one :=
  decisionRestored problem controller two t (resetEveryDecision t)

#print axioms decisionRadiusOne

theorem safeResets : PhotonRecGenPolicy.SafeResets problem := by
  intro t
  exact (PhotonRecGenPolicy.safeIff problem t one).mp rfl

#print axioms safeResets

theorem floorStep : PhotonRecGenPolicy.FloorStep problem :=
  fun _ => True.intro

#print axioms floorStep

/-- Every application obligation is proved, including actual argmax,
finite rival coverage, and both pre/post-restoration error clauses. -/
theorem coupling (T : Nat) : Coupling problem controller two T trajectory := by
  refine {
    initial := ?_
    referenceMember := ?_
    approximateMember := ?_
    argmax := ?_
    winnerCalibration := ?_
    rivalCoverage := ?_
    winnerScoreLower := ?_
    rivalScoreUpper := ?_
    updateError := ?_
    noResetResidual := ?_
    restorationResidual := ?_
  }
  · rw [decisionRadiusOne]
    exact leRefl one
  · exact fun _ _ _ => Or.inl rfl
  · exact fun _ _ _ => Or.inl rfl
  · intro _ _ _ j _
    cases j with
    | zero => exact leRefl two
    | succ _ => exact True.intro
  · exact fun _ _ _ => rfl
  · intro _ _ _ j member different
    cases member with
    | inl same => exact False.elim (different same)
    | inr same =>
      refine ⟨zero, True.intro, ?_⟩
      rw [same]
      rfl
  · exact fun _ _ _ => True.intro
  · intro _ _ _ j _ different
    cases j with
    | zero => exact False.elim (different rfl)
    | succ _ => exact True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ _ => True.intro
  · exact fun _ _ _ _ => True.intro

#print axioms coupling

theorem resetCount (t : Nat) :
    (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) controller two t).count = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (match resetAt problem controller two t with
      | false => (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) controller two t).count
      | true => succ (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) controller two t).count) = succ t
    rw [resetEveryDecision, ih]

#print axioms resetCount

/-- The first reset precedes token zero, and the next precedes token one.
Two processed tokens charge exactly these two resets. -/
theorem twoDecisionPhase :
    resetAt problem controller two zero = true ∧
    resetAt problem controller two one = true ∧
    decisionRadius problem controller two zero = one ∧
    preRadius problem controller two one = two ∧
    decisionRadius problem controller two one = one ∧
    (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) controller two two).count = two :=
  ⟨resetEveryDecision zero, resetEveryDecision one, decisionRadiusOne zero,
    preRadiusTwo one, decisionRadiusOne one, resetCount two⟩

#print axioms twoDecisionPhase

/-- A complete nonvacuous invocation of the combined theorem.  The actual
two-token path agrees, and every full-box-certified policy pays at least two
resets for these two decisions. -/
theorem twoDecisionsCertifiedAndOptimal :
    PhotonRecGenPolicy.Certified problem controller two two ∧
    (∀ n, Le n two → CommonPast trajectory n ∧
      Le (trajectory.error n) (decisionRadius problem controller two n)) ∧
    (∀ q, PhotonRecGenPolicy.Certified problem q two two →
      Le two (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) q two two).count) := by
  have proved := greedyRealizesOptimalPath problem two two trajectory
    safeResets floorStep True.intro (coupling two)
  refine ⟨proved.1, proved.2.1, ?_⟩
  intro q feasible
  have minimum := (proved.2.2 q feasible two (leRefl two)).1
  change Le (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) controller two two).count
    (PhotonRecGenSchedule.run (PhotonRecGenPolicy.model problem) q two two).count at minimum
  rw [resetCount] at minimum
  exact minimum

#print axioms twoDecisionsCertifiedAndOptimal

end PhotonPolicyBridge.Example
