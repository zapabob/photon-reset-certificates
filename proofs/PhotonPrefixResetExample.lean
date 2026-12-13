import PhotonPrefixVM

/-!
A nonempty two-candidate realization of the complete assumptions, for
every finite horizon and every reset schedule.  Both gains are one,
ordinary transitions increase the actual error by one, and every reset
leaves actual error exactly one.  Thus neither exact resets nor a spacing
condition on resets is needed for consistency of the theorem's premises.

This is a mathematical witness, not a fitted or measured language model.
The reference and approximate sequences are explicitly the winning token.
-/

namespace PhotonPrefixVM.ResetExample

open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPrefixVM.Arithmetic

def one : Nat := succ zero

theorem mulOne (b : Nat) : mul one b = b := zeroAdd b

#print axioms mulOne

/-- Only the fields used by the envelope matter in this preliminary data. -/
def bare (N : Nat) (resets : Nat → Bool) : Data Bool where
  horizon := N
  reference := fun _ => false
  approximate := fun _ => false
  candidates := fun _ _ => True
  score := fun _ _ => zero
  approxScore := fun _ _ => zero
  error := fun _ => zero
  stateGain := fun _ => one
  localError := fun _ => one
  scoreGain := fun _ => one
  eta := fun _ => one
  reset := resets

def winnerScore (N : Nat) (resets : Nat → Bool) (t : Nat) : Nat :=
  succ (add (envelope (bare N resets) t) (envelope (bare N resets) t))

def model (N : Nat) (resets : Nat → Bool) : Data Bool :=
  { bare N resets with
    error := fun t => envelope (bare N resets) t
    score := fun t j => match j with
      | false => winnerScore N resets t
      | true => zero
    approxScore := fun t j => match j with
      | false => winnerScore N resets t
      | true => zero }

theorem modelEnvelope (N : Nat) (resets : Nat → Bool) (t : Nat) :
    envelope (model N resets) t = envelope (bare N resets) t := rfl

#print axioms modelEnvelope

theorem allAssumptions (N : Nat) (resets : Nat → Bool) :
    Assumptions (model N resets) := by
  refine {
    initial := ?_
    referenceMember := ?_
    approximateMember := ?_
    approximateArgmax := ?_
    winnerScoreLower := ?_
    rivalScoreUpper := ?_
    strictMargin := ?_
    ordinaryPropagation := ?_
    restoredError := ?_
  }
  · exact leRefl one
  · intro _ _ _
    exact True.intro
  · intro _ _ _
    exact True.intro
  · intro t _ _ j _
    cases j with
    | false => exact leRefl (winnerScore N resets t)
    | true => exact True.intro
  · intro t _ _
    exact addMono (leRefl (winnerScore N resets t))
      (show Le zero (mul one (envelope (bare N resets) t)) from True.intro)
  · intro t _ _ j _ different
    cases j with
    | false => exact False.elim (different rfl)
    | true => exact True.intro
  · intro t _ _ j _ different
    cases j with
    | false => exact False.elim (different rfl)
    | true =>
      change Lt
        (add zero
          (add (mul one (envelope (bare N resets) t))
            (mul one (envelope (bare N resets) t))))
        (succ (add (envelope (bare N resets) t) (envelope (bare N resets) t)))
      rw [mulOne, zeroAdd]
      exact leRefl (add (envelope (bare N resets) t) (envelope (bare N resets) t))
  · intro t _ _ ordinary
    change Le (envelope (bare N resets) (succ t))
      (add (mul one (envelope (bare N resets) t)) one)
    rw [envelopeOrdinary (bare N resets) t ordinary]
    exact leRefl _
  · intro t _ _ restored
    change Le (envelope (bare N resets) (succ t)) one
    rw [envelopeReset (bare N resets) t restored]
    exact leRefl one

#print axioms allAssumptions

/-- The main finite theorem really applies to this whole family of schedules. -/
theorem arbitraryResetPath (N : Nat) (resets : Nat → Bool) :
    ∀ n, Le n N →
      Prefix (model N resets) n ∧
      Le ((model N resets).error n) (envelope (model N resets) n) :=
  finiteGreedyPath (model N resets) (allAssumptions N resets)

#print axioms arbitraryResetPath

theorem initialErrorOne (N : Nat) (resets : Nat → Bool) :
    (model N resets).error zero = one := rfl

#print axioms initialErrorOne

/-- A restoration leaves positive error, even when the previous step reset. -/
theorem restoredErrorOne (N : Nat) (resets : Nat → Bool) (t : Nat)
    (restored : resets (succ t) = true) :
    (model N resets).error (succ t) = one :=
  envelopeReset (bare N resets) t restored

#print axioms restoredErrorOne

theorem ordinaryErrorSuccessor (N : Nat) (resets : Nat → Bool) (t : Nat)
    (ordinary : resets (succ t) = false) :
    (model N resets).error (succ t) = succ ((model N resets).error t) := by
  change envelope (bare N resets) (succ t) = succ (envelope (bare N resets) t)
  rw [envelopeOrdinary (bare N resets) t ordinary]
  change add (mul one (envelope (bare N resets) t)) one = _
  rw [mulOne]
  rfl

#print axioms ordinaryErrorSuccessor

end PhotonPrefixVM.ResetExample
