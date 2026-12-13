/- Equality in any of the three upper bounds forces all sixteen masses
   to coincide. No assumptions on p beyond index 15 are needed. -/
import Rank16

namespace Extrema
open Rank16

def Flat (p : Nat → Nat) := 0 < p 15 ∧ ∀ i, i < 16 → p i = p 15

theorem equalParts {a b c d : Nat} (ac : a ≤ c) (bd : b ≤ d)
    (sum : a+b = c+d) : a = c ∧ b = d := by
  constructor
  · cases Nat.eq_or_lt_of_le ac with
    | inl h => exact h
    | inr h =>
      have lt := Nat.add_lt_add_of_lt_of_le h bd
      rw [sum] at lt
      exact absurd lt (Nat.lt_irrefl _)
  · cases Nat.eq_or_lt_of_le bd with
    | inl h => exact h
    | inr h =>
      have lt := Nat.add_lt_add_of_le_of_lt ac h
      rw [sum] at lt
      exact absurd lt (Nat.lt_irrefl _)

-- Equality in an ordered sum forces equality in each summand.
theorem sumRigidity (f g : Nat → Nat) (a b n : Nat)
    (le : ∀ i, i < n → f (a+i) ≤ g (b+i)) :
    mass f a n ≤ mass g b n ∧
    (mass f a n = mass g b n → ∀ i, i < n → f (a+i) = g (b+i)) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨prev, same⟩ := ih (fun i hi => le i (Nat.lt_succ_of_lt hi))
    have last := le n (Nat.lt_succ_self _)
    refine ⟨Nat.add_le_add prev last, ?_⟩
    intro sum i hi
    have parts := equalParts prev last sum
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq => subst i; exact parts.2
    | inr lt => exact same parts.1 i lt

variable {p : Nat → Nat}

theorem constantPrefix (same : ∀ i, i < 16 → p i = p 15) (n : Nat) (hn : n ≤ 16) :
    mass p 0 n = n * p 15 := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [mass, ih (Nat.le_of_succ_le hn), Nat.zero_add, same n hn, Nat.succ_mul]

theorem flatFromEnds (ordered : Ranked p) (hs : 0 < mass p 0 8)
    (ends : p 0 ≤ p 15) : Flat p := by
  have same : ∀ i, i < 16 → p i = p 15 := by
    intro i hi
    exact Nat.le_antisymm (Nat.le_trans (ordered 0 i (Nat.zero_le i) hi) ends)
      (ordered i 15 (Nat.le_of_lt_succ hi) (by decide))
  refine ⟨?_, same⟩
  cases Nat.eq_or_lt_of_le (Nat.zero_le (p 15)) with
  | inr pos => exact pos
  | inl zero =>
    rw [constantPrefix same 8 (by decide), ← zero] at hs
    exact absurd hs (Nat.not_lt_zero _)

theorem flatFromLast (ordered : Ranked p) (hs : 0 < mass p 0 8)
    (n : Nat) (pos : 0 < n) (hn : n ≤ 16)
    (attains : Eqv (p 15) (mass p 0 n) 1 n) : Flat p := by
  have eq := attains.2.2
  rw [Nat.mul_comm, Nat.one_mul, ← flatMass] at eq
  have each := sumRigidity (fun _ => p 15) p 0 0 n (by
    intro i hi
    rw [Nat.zero_add]
    exact ordered i 15 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hn)) (by decide))
  exact flatFromEnds ordered hs (Nat.le_of_eq (each.2 eq 0 pos).symm)

theorem flatFromRatio (ordered : Ranked p) (hs : 0 < mass p 0 8)
    (attains : Eqv (mass p 0 16) (mass p 0 8) 2 1) : Flat p := by
  have eq := attains.2.2
  have split : mass p 0 16 = mass p 0 8 + mass p 8 8 := splitMass p 8 8
  rw [Nat.mul_one, Nat.two_mul, split] at eq
  have tail := (equalParts (Nat.le_refl _) (shiftBound ordered 8 (Nat.le_refl _)) eq).2
  have each := (sumRigidity p p 8 0 8 (fun i hi =>
    ordered _ _ (Nat.add_le_add_right (Nat.zero_le 8) i) (Nat.add_le_add_left hi 8))).2 tail
  have first : p 8 = p 0 := each 0 (by decide)
  have last : p 15 = p 7 := each 7 (by decide)
  apply flatFromEnds ordered hs
  rw [← first, last]
  exact ordered 7 8 (by decide) (by decide)

theorem upperEquality (ordered : Ranked p) (hs : 0 < mass p 0 8) :
    (Eqv (p 15) (mass p 0 8) 1 8 ↔ Flat p) ∧
    (Eqv (p 15) (mass p 0 16) 1 16 ↔ Flat p) ∧
    (Eqv (mass p 0 16) (mass p 0 8) 2 1 ↔ Flat p) := by
  refine ⟨⟨flatFromLast ordered hs 8 (by decide) (by decide), ?_⟩,
          ⟨flatFromLast ordered hs 16 (by decide) (by decide), ?_⟩,
          ⟨flatFromRatio ordered hs, ?_⟩⟩
  · intro h
    refine ⟨hs, by decide, ?_⟩
    rw [constantPrefix h.2 8 (by decide), Nat.one_mul, Nat.mul_comm]
  · intro h
    rw [constantPrefix h.2 16 (by decide)]
    exact ⟨Nat.mul_pos (by decide) h.1, by decide, by rw [Nat.one_mul, Nat.mul_comm]⟩
  · intro h
    refine ⟨hs, by decide, ?_⟩
    rw [constantPrefix h.2 16 (by decide), constantPrefix h.2 8 (by decide),
        Nat.mul_one, ← Rank16.mulAssoc]

theorem massZero (p : Nat → Nat) (a n : Nat) :
    mass p a n = 0 ↔ ∀ i, i < n → p (a+i) = 0 := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro eq i hi
      have parts := equalParts (Nat.zero_le (mass p a n)) (Nat.zero_le (p (a+n))) eq.symm
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl same => subst i; exact parts.2.symm
      | inr lt => exact ih.mp parts.1.symm i lt
    · intro h
      rw [mass, ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self _)]

theorem lowerScale (hs : 0 < mass p 0 8) :
    Eqv (mass p 0 16) (mass p 0 8) 1 1 ↔ ∀ i, i < 8 → p (8+i) = 0 := by
  have split : mass p 0 16 = mass p 0 8 + mass p 8 8 := splitMass p 8 8
  constructor
  · intro attains
    have eq := attains.2.2
    rw [Nat.mul_one, Nat.one_mul, split] at eq
    have parts := equalParts (Nat.le_refl (mass p 0 8)) (Nat.zero_le (mass p 8 8)) eq.symm
    exact (massZero p 8 8).mp parts.2.symm
  · intro same
    refine ⟨hs, by decide, ?_⟩
    rw [Nat.mul_one, Nat.one_mul, split, (massZero p 8 8).mpr same, Nat.add_zero]

theorem zeroCoefficient (q d : Nat) (hd : 0 < d) : Eqv q d 0 1 ↔ q = 0 := by
  constructor
  · intro h
    have eq := h.2.2
    rw [Nat.mul_one, Nat.zero_mul] at eq
    exact eq
  · intro h
    exact ⟨hd, by decide, by rw [Nat.mul_one, Nat.zero_mul, h]⟩

end Extrema

#print axioms Extrema.equalParts
#print axioms Extrema.sumRigidity
#print axioms Extrema.constantPrefix
#print axioms Extrema.flatFromEnds
#print axioms Extrema.flatFromLast
#print axioms Extrema.flatFromRatio
#print axioms Extrema.upperEquality
#print axioms Extrema.massZero
#print axioms Extrema.lowerScale
#print axioms Extrema.zeroCoefficient
