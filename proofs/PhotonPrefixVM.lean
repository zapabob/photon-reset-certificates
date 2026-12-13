import PhotonPrefixArithmetic

/-!
Finite greedy path preservation with arbitrary, possibly inexact restorations.

Foundation: PhotonRecGenPeano defines addition, multiplication, and order by
recursion on Nat.zero/Nat.succ.  PhotonPrefixArithmetic proves the order facts
used below by explicit induction.  No identification of Lean's inductive
dependent type theory with first-order Peano arithmetic is asserted.

Boundary convention: error t is measured before selecting token t.  A reset
at succ t takes place after token t has been selected and before token succ t
is scored.  reset 0 is ignored.  A reset at N affects the terminal error e N,
although the theorem makes decisions only at times strictly below N.

All operations add/mul/Le/Lt below are the explicitly recursive operations,
not arithmetic automation.  All score/state assumptions are restricted to
the finite horizon and the relevant common prefix.  A restoration need not
be exact, need not improve the error bound, and may follow another reset.
-/

namespace PhotonPrefixVM

open Nat (zero succ)
open PhotonRecGenPeano
open Arithmetic

/-- All sequences are total for convenience; only boundaries 0,...,N and
decisions 0,...,N-1 are inspected by the main theorem. -/
structure Data (Token : Type) where
  horizon : Nat
  reference : Nat → Token
  approximate : Nat → Token
  candidates : Nat → Token → Prop
  score : Nat → Token → Nat
  approxScore : Nat → Token → Nat
  error : Nat → Nat
  stateGain : Nat → Nat
  localError : Nat → Nat
  scoreGain : Nat → Nat
  eta : Nat → Nat
  reset : Nat → Bool

/-- Agreement concerns exactly the tokens already emitted. -/
def Prefix {Token : Type} (p : Data Token) (n : Nat) : Prop :=
  ∀ i, Lt i n → p.reference i = p.approximate i

/-- The bound is defined without reading either decision sequence or the
actual error.  In the reset branch the previous bound is discarded. -/
def envelope {Token : Type} (p : Data Token) (n : Nat) : Nat :=
  Nat.rec (p.eta zero)
    (fun t bound =>
      match p.reset (succ t) with
      | false => add (mul (p.stateGain t) bound) (p.localError t)
      | true => p.eta (succ t)) n

def scoreBudget {Token : Type} (p : Data Token) (t : Nat) : Nat :=
  mul (p.scoreGain t) (envelope p t)

/-- Each conditional hypothesis is usable only after its prefix has been
established.  In particular no field asserts next-token agreement or a
global actual-error bound. -/
structure Assumptions {Token : Type} (p : Data Token) : Prop where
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
  strictMargin : ∀ t, Lt t p.horizon → Prefix p t →
    ∀ j, p.candidates t j → j ≠ p.reference t →
      Lt (add (p.score t j) (add (scoreBudget p t) (scoreBudget p t)))
        (p.score t (p.reference t))
  ordinaryPropagation : ∀ t, Lt t p.horizon → Prefix p (succ t) →
    p.reset (succ t) = false →
      Le (p.error (succ t))
        (add (mul (p.stateGain t) (p.error t)) (p.localError t))
  restoredError : ∀ t, Lt t p.horizon → Prefix p (succ t) →
    p.reset (succ t) = true →
      Le (p.error (succ t)) (p.eta (succ t))

theorem envelopeZero {Token : Type} (p : Data Token) :
    envelope p zero = p.eta zero := rfl

#print axioms envelopeZero

theorem envelopeOrdinary {Token : Type} (p : Data Token) (t : Nat)
    (h : p.reset (succ t) = false) :
    envelope p (succ t) =
      add (mul (p.stateGain t) (envelope p t)) (p.localError t) := by
  change (match p.reset (succ t) with
    | false => add (mul (p.stateGain t) (envelope p t)) (p.localError t)
    | true => p.eta (succ t)) = _
  rw [h]

#print axioms envelopeOrdinary

theorem envelopeReset {Token : Type} (p : Data Token) (t : Nat)
    (h : p.reset (succ t) = true) :
    envelope p (succ t) = p.eta (succ t) := by
  change (match p.reset (succ t) with
    | false => add (mul (p.stateGain t) (envelope p t)) (p.localError t)
    | true => p.eta (succ t)) = _
  rw [h]

#print axioms envelopeReset

theorem prefixZero {Token : Type} (p : Data Token) : Prefix p zero := by
  intro i hi
  exact False.elim hi

#print axioms prefixZero

theorem prefixExtend {Token : Type} (p : Data Token) (t : Nat)
    (hp : Prefix p t) (hw : p.reference t = p.approximate t) :
    Prefix p (succ t) := by
  intro i hi
  cases ltSuccCases hi with
  | inl earlier => exact hp i earlier
  | inr last =>
    cases last
    exact hw

#print axioms prefixExtend

theorem prefixRestrict {Token : Type} (p : Data Token) {m n : Nat}
    (hp : Prefix p n) (hmn : Le m n) : Prefix p m := by
  intro i hi
  exact hp i (ltLeTrans hi hmn)

#print axioms prefixRestrict

/-- Explicit addition/order proof of the two-error margin calculation.
Only the adverse side of each score deviation is required. -/
theorem strictPairwise {u v uHat vHat B : Nat}
    (winnerLower : Le u (add uHat B))
    (rivalUpper : Le vHat (add v B))
    (margin : Lt (add v (add B B)) u) : Lt vHat uHat := by
  have h : Le (add (succ vHat) B) (succ (add v (add B B))) := by
    rw [succAdd, ← addAssoc]
    exact addRight rivalUpper B
  exact addCancelRight (leTrans h (leTrans margin winnerLower))

#print axioms strictPairwise

/-- An actual-error bound is supplied here by the induction hypothesis;
it is not a field of Assumptions. -/
theorem strictWinnerAt {Token : Type} (p : Data Token) (h : Assumptions p)
    (t : Nat) (ht : Lt t p.horizon) (hp : Prefix p t)
    (he : Le (p.error t) (envelope p t))
    (j : Token) (hj : p.candidates t j) (hne : j ≠ p.reference t) :
    Lt (p.approxScore t j) (p.approxScore t (p.reference t)) := by
  have scaled : Le (mul (p.scoreGain t) (p.error t)) (scoreBudget p t) :=
    mulMonoRight (p.scoreGain t) he
  have lower := leTrans (h.winnerScoreLower t ht hp)
    (addMono (leRefl (p.approxScore t (p.reference t))) scaled)
  have upper := leTrans (h.rivalScoreUpper t ht hp j hj hne)
    (addMono (leRefl (p.score t j)) scaled)
  exact strictPairwise lower upper (h.strictMargin t ht hp j hj hne)

#print axioms strictWinnerAt

/-- The argmax hypothesis permits ties.  The strict reference margin
eliminates a tie with the reference winner after perturbation.  Decidable
equality is computational data on Token, not a classical choice principle. -/
theorem selectionMatches {Token : Type} [DecidableEq Token]
    (p : Data Token) (h : Assumptions p)
    (t : Nat) (ht : Lt t p.horizon) (hp : Prefix p t)
    (he : Le (p.error t) (envelope p t)) :
    p.reference t = p.approximate t := by
  cases decEq (p.approximate t) (p.reference t) with
  | isTrue equal => exact equal.symm
  | isFalse different =>
    have strict := strictWinnerAt p h t ht hp he (p.approximate t)
      (h.approximateMember t ht hp) different
    have maximal := h.approximateArgmax t ht hp (p.reference t)
      (h.referenceMember t ht hp)
    exact False.elim (ltNotLe strict maximal)

#print axioms selectionMatches

/-- This lemma is invoked only after the new decision has been proved
equal.  The reset branch uses its own supplied error bound, not zero. -/
theorem boundedTransition {Token : Type} (p : Data Token) (h : Assumptions p)
    (t : Nat) (ht : Lt t p.horizon) (hp : Prefix p (succ t))
    (he : Le (p.error t) (envelope p t)) :
    Le (p.error (succ t)) (envelope p (succ t)) := by
  cases hr : p.reset (succ t) with
  | false =>
    rw [envelopeOrdinary p t hr]
    exact leTrans (h.ordinaryPropagation t ht hp hr)
      (addMono (mulMonoRight (p.stateGain t) he) (leRefl (p.localError t)))
  | true =>
    rw [envelopeReset p t hr]
    exact h.restoredError t ht hp hr

#print axioms boundedTransition

/-- Main theorem: simultaneous finite induction proves BOTH the emitted
prefix and the error bound at every boundary n <= N.  No hypothesis about
scores or state propagation is required away from the common prefix.
The reset schedule on boundaries 1,...,N is completely arbitrary. -/
theorem finiteGreedyPath {Token : Type} [DecidableEq Token]
    (p : Data Token) (h : Assumptions p) :
    ∀ n, Le n p.horizon → Prefix p n ∧ Le (p.error n) (envelope p n) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨prefixZero p, h.initial⟩
  | succ t ih =>
    intro within
    have previous := ih (leTrans (leSucc t) within)
    have tokenEqual := selectionMatches p h t within previous.1 previous.2
    have nextPrefix := prefixExtend p t previous.1 tokenEqual
    have nextError := boundedTransition p h t within nextPrefix previous.2
    exact ⟨nextPrefix, nextError⟩

#print axioms finiteGreedyPath

theorem terminalGuarantee {Token : Type} [DecidableEq Token]
    (p : Data Token) (h : Assumptions p) :
    Prefix p p.horizon ∧ Le (p.error p.horizon) (envelope p p.horizon) :=
  finiteGreedyPath p h p.horizon (leRefl p.horizon)

#print axioms terminalGuarantee

theorem everyDecision {Token : Type} [DecidableEq Token]
    (p : Data Token) (h : Assumptions p) :
    ∀ t, Lt t p.horizon → p.reference t = p.approximate t :=
  (terminalGuarantee p h).1

#print axioms everyDecision

end PhotonPrefixVM
