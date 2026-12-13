import SpeculativePrefix

/- A packing witness certifies a lower bound for a single, fixed row
   family. Its rows are indexed by reference decisions, not draft slots. -/
namespace PublishedRows
open SpeculativePrefix

def cost (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p n then (cost p n).succ else cost p n

def Covers (left : Nat → Nat) (miss p : Nat → Bool) (T : Nat) :=
  ∀ t, t < T → miss t = true → ∃ i, left t ≤ i ∧ i ≤ t ∧ p i = true

inductive Packing (left : Nat → Nat) (miss : Nat → Bool) : Nat → Nat → Prop where
  | empty (T) : Packing left miss 0 T
  | more {T k t} : t < T → left t ≤ t → miss t = true →
      Packing left miss k (left t) → Packing left miss k.succ T

theorem step (p : Nat → Bool) (n : Nat) : cost p n ≤ cost p n.succ := by
  change cost p n ≤ (if p n then (cost p n).succ else cost p n)
  cases p n
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem monotone (p : Nat → Bool) {i n : Nat} (h : i ≤ n) : cost p i ≤ cost p n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (step p _)

theorem lower {left : Nat → Nat} {miss p : Nat → Bool} {k T : Nat}
    (w : Packing left miss k T) (ok : Covers left miss p T) : k ≤ cost p T := by
  induction w with
  | empty => exact Nat.zero_le _
  | @more T k t lt le failed _ ih =>
    obtain ⟨i, lo, hi, paid⟩ := ok t lt failed
    have before := ih (fun u hu => ok u (Nat.lt_trans hu (Nat.lt_of_le_of_lt le lt)))
    have exactStep : cost p i.succ = (cost p i).succ := ite_eq_left paid
    have enough := Nat.succ_le_succ (Nat.le_trans before (monotone p lo))
    have paidAt : k.succ ≤ cost p i.succ := exactStep.symm ▸ enough
    exact Nat.le_trans paidAt (monotone p (Nat.lt_of_le_of_lt hi lt))

theorem optimum {left : Nat → Nat} {miss : Nat → Bool} {k T : Nat}
    (w : Packing left miss k T) (verify : (Nat → Bool) → Predictor)
    (draft : (Nat → Bool) → List Nat) (r : Predictor) (h : History)
    (stop : Nat → Bool) (cap : Nat) (chosen : Nat → Bool)
    (pick : Covers left miss chosen T) (budget : cost chosen T ≤ k)
    (horizon : ∀ p, Covers left miss p T → (emit (verify p) h (draft p) stop cap).length ≤ T)
    (sound : ∀ p, Covers left miss p T → ∀ i, i < T →
      verify p (afterRows r h i) = r (afterRows r h i)) :
    let tokens := emit (verify chosen) h (draft chosen) stop cap
    tokens = greedy r h tokens.length ∧ cost chosen T = k ∧
      ∀ p, Covers left miss p T → cost chosen T ≤ cost p T :=
  scheduleTransfer (fun p => Covers left miss p T) (fun p => cost p T)
    verify draft r h stop cap k chosen pick budget (fun _ ok => lower w ok)
    (fun p ok i hi => sound p ok i (Nat.lt_of_lt_of_le hi (horizon p ok)))

theorem paidZero : cost (fun _ => false) 1 = 0 ∧ cost (fun _ => true) 1 = 1 := ⟨rfl, rfl⟩

end PublishedRows
#print axioms PublishedRows.step
#print axioms PublishedRows.monotone
#print axioms PublishedRows.lower
#print axioms PublishedRows.optimum
#print axioms PublishedRows.paidZero
