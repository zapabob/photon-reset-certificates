import PhotonPrefixVM

/-!
Sharpness and satisfiability controls for the finite-prefix theorem.
The negative control changes exactly the strictness of the margin field.
Its state hypotheses even hold unconditionally; failure is caused by a tie.
The positive control admits every reset schedule, with restoration error one.
-/

namespace PhotonPrefixVM.Examples

open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPrefixVM.Arithmetic

/-- The fields are identical to Assumptions except that strictMargin is
replaced by the weak inequality weakMargin. -/
structure WeakMarginAssumptions {Token : Type} (p : Data Token) : Prop where
  initial : Le (p.error zero) (p.eta zero)
  referenceMember : ∀ t, Lt t p.horizon → Prefix p t →
    p.candidates t (p.reference t)
  approximateMember : ∀ t, Lt t p.horizon → Prefix p t →
    p.candidates t (p.approximate t)
  approximateArgmax : ∀ t, Lt t p.horizon → Prefix p t →
    ∀ j, p.candidates t j →
      Le (p.approxScore t j) (p.approxScore t (p.approximate t))
  winnerScoreLower : ∀ t, Lt t p.horizon → Prefix p t →
    Le (p.score t (p.reference t))
      (add (p.approxScore t (p.reference t))
        (mul (p.scoreGain t) (p.error t)))
  rivalScoreUpper : ∀ t, Lt t p.horizon → Prefix p t →
    ∀ j, p.candidates t j → j ≠ p.reference t →
      Le (p.approxScore t j)
        (add (p.score t j) (mul (p.scoreGain t) (p.error t)))
  weakMargin : ∀ t, Lt t p.horizon → Prefix p t →
    ∀ j, p.candidates t j → j ≠ p.reference t →
      Le (add (p.score t j) (add (scoreBudget p t) (scoreBudget p t)))
        (p.score t (p.reference t))
  ordinaryPropagation : ∀ t, Lt t p.horizon → Prefix p (succ t) →
    p.reset (succ t) = false →
      Le (p.error (succ t))
        (add (mul (p.stateGain t) (p.error t)) (p.localError t))
  restoredError : ∀ t, Lt t p.horizon → Prefix p (succ t) →
    p.reset (succ t) = true →
      Le (p.error (succ t)) (p.eta (succ t))

def tieData : Data Bool where
  horizon := succ zero
  reference := fun _ => true
  approximate := fun _ => false
  candidates := fun _ _ => True
  score := fun _ b => match b with
    | false => zero
    | true => succ (succ zero)
  approxScore := fun _ _ => succ zero
  error := fun _ => succ zero
  stateGain := fun _ => succ zero
  localError := fun _ => zero
  scoreGain := fun _ => succ zero
  eta := fun _ => succ zero
  reset := fun _ => false

theorem tieTimeZero (t : Nat) (h : Lt t tieData.horizon) : t = zero := by
  cases t with
  | zero => rfl
  | succ t => exact False.elim h

#print axioms tieTimeZero

theorem tieSatisfiesWeakAssumptions : WeakMarginAssumptions tieData := by
  constructor
  · exact True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ _ _ => True.intro
  · exact fun _ _ _ => True.intro
  · intro _ _ _ j _ different
    cases j with
    | false => exact True.intro
    | true => exact False.elim (different rfl)
  · intro t ht _ j _ different
    cases tieTimeZero t ht
    cases j with
    | false => exact True.intro
    | true => exact False.elim (different rfl)
  · exact fun _ _ _ _ => True.intro
  · exact fun _ _ _ _ => True.intro

#print axioms tieSatisfiesWeakAssumptions

theorem tieBreaksFirstPrefix : ¬ Prefix tieData (succ zero) := by
  intro hp
  have impossible : true = false := hp zero (leRefl (succ zero))
  cases impossible

#print axioms tieBreaksFirstPrefix

/-- A weak reference gap of exactly twice the error permits an incorrect
argmax through a tie, even when every other hypothesis is satisfied. -/
theorem strictThresholdSharpness :
    WeakMarginAssumptions tieData ∧ ¬ Prefix tieData (succ zero) :=
  ⟨tieSatisfiesWeakAssumptions, tieBreaksFirstPrefix⟩

#print axioms strictThresholdSharpness

theorem tieFailsStrictMargin :
    ¬ (∀ t, Lt t tieData.horizon → Prefix tieData t →
      ∀ j, tieData.candidates t j → j ≠ tieData.reference t →
        Lt (add (tieData.score t j)
          (add (scoreBudget tieData t) (scoreBudget tieData t)))
          (tieData.score t (tieData.reference t))) := by
  intro margin
  have different : false ≠ tieData.reference zero := by
    intro impossible
    cases impossible
  have impossible := margin zero (leRefl (succ zero)) (prefixZero tieData)
    false True.intro different
  exact notSuccLeSelf (succ (succ zero)) impossible

#print axioms tieFailsStrictMargin

/-- The reference/approximate scores differ, the error is nonzero, and any
schedule is allowed, including adjacent restorations with error one. -/
def positiveData (N : Nat) (r : Nat → Bool) : Data Bool where
  horizon := N
  reference := fun _ => true
  approximate := fun _ => true
  candidates := fun _ _ => True
  score := fun _ b => match b with
    | false => zero
    | true => succ (succ (succ zero))
  approxScore := fun _ b => match b with
    | false => succ zero
    | true => succ (succ zero)
  error := fun _ => succ zero
  stateGain := fun _ => succ zero
  localError := fun _ => zero
  scoreGain := fun _ => succ zero
  eta := fun _ => succ zero
  reset := r

theorem positiveEnvelope (N : Nat) (r : Nat → Bool) (n : Nat) :
    envelope (positiveData N r) n = succ zero := by
  induction n with
  | zero => rfl
  | succ t ih =>
    cases hr : r (succ t) with
    | false =>
      rw [envelopeOrdinary (positiveData N r) t hr, ih]
      rfl
    | true => exact envelopeReset (positiveData N r) t hr

#print axioms positiveEnvelope

theorem positiveAssumptions (N : Nat) (r : Nat → Bool) :
    Assumptions (positiveData N r) := by
  constructor
  · exact True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro
  · intro _ _ _ j _
    cases j with
    | false => exact True.intro
    | true => exact True.intro
  · exact fun _ _ _ => True.intro
  · intro _ _ _ j _ different
    cases j with
    | false => exact True.intro
    | true => exact False.elim (different rfl)
  · intro t _ _ j _ different
    cases j with
    | false =>
      change Lt (add zero
        (add (mul (succ zero) (envelope (positiveData N r) t))
          (mul (succ zero) (envelope (positiveData N r) t))))
          (succ (succ (succ zero)))
      rw [positiveEnvelope]
      exact True.intro
    | true => exact False.elim (different rfl)
  · exact fun _ _ _ _ => True.intro
  · exact fun _ _ _ _ => True.intro

#print axioms positiveAssumptions

/-- The main theorem is instantiable at every finite horizon and every reset
schedule with strictly positive actual error and restoration error. -/
theorem arbitraryErrorfulResetExample (N : Nat) (r : Nat → Bool) :
    ∀ n, Le n N →
      Prefix (positiveData N r) n ∧
      Le ((positiveData N r).error n) (envelope (positiveData N r) n) :=
  finiteGreedyPath (positiveData N r) (positiveAssumptions N r)

#print axioms arbitraryErrorfulResetExample

end PhotonPrefixVM.Examples
