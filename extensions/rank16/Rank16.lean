/- Ranked nonnegative integer masses at a common scale, indexed from zero.
   A fraction comparison includes both denominator checks. There is no
   truncated division, floating-point operation or model-level assumption. -/
namespace Rank16

def mass (p : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mass p start n + p (start + n)

def Ranked (p : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j < 16 → p j ≤ p i

def LEq (a b c d : Nat) := 0 < b ∧ 0 < d ∧ a * d ≤ c * b
def Eqv (a b c d : Nat) := 0 < b ∧ 0 < d ∧ a * d = c * b
def Less (a b c d : Nat) := 0 < b ∧ 0 < d ∧ a * d < c * b

variable {p : Nat → Nat}

theorem shiftBound (ordered : Ranked p) (n : Nat) (h : n ≤ 8) :
    mass p 8 n ≤ mass p 0 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hn := Nat.le_of_succ_le h
    have hi : 8 + n < 16 := Nat.add_le_add_left h 8
    exact Nat.add_le_add (ih hn) (ordered _ _ (Nat.add_le_add_right (Nat.zero_le 8) n) hi)

theorem splitMass (p : Nat → Nat) (k n : Nat) :
    mass p 0 (k + n) = mass p 0 k + mass p k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass p 0 (k+n) + p (0+(k+n)) =
      mass p 0 k + (mass p k n + p (k+n))
    rw [ih, Nat.zero_add, Nat.add_assoc]

theorem lastLower (ordered : Ranked p) (n : Nat) (h : n ≤ 16) :
    n * p 15 ≤ mass p 0 n := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.succ_mul, mass, Nat.zero_add]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le h))
      (ordered n 15 (Nat.le_of_succ_le_succ h) (Nat.le_refl 16))

theorem scaleBounds {s t : Nat} (pos : 0 < s) (bound : t ≤ s) :
    LEq 1 1 (s + t) s ∧ LEq (s + t) s 2 1 := by
  constructor
  · refine ⟨Nat.le_refl 1, pos, ?_⟩
    rw [Nat.one_mul, Nat.mul_one]
    exact Nat.le_add_right _ _
  · refine ⟨pos, Nat.le_refl 1, ?_⟩
    rw [Nat.mul_one, Nat.two_mul]
    exact Nat.add_le_add_left bound s

-- Prove the product law by recursion. The library proof of Nat.mul_assoc
-- in Lean 4.36.0 depends on propext.
theorem mulAssoc (a u s : Nat) : a * u * s = a * (u * s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change a * u * s + a * u = a * (u * s + u)
    rw [ih, Nat.mul_add]

-- (a / u) * (u / s) = a / s
theorem rescale {u s : Nat} (a : Nat) (hs : 0 < s) (hu : 0 < u) :
    Eqv (a * u) (u * s) a s :=
  ⟨Nat.mul_pos hu hs, hs, mulAssoc a u s⟩

theorem correctedLarger {a s t : Nat} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Less a (s + t) a s := by
  have lt := Nat.add_lt_add_left ht s
  exact ⟨Nat.lt_trans hs lt, hs, Nat.mul_lt_mul_of_pos_left lt ha⟩

theorem orderedScale (ordered : Ranked p) (hs : 0 < mass p 0 8) :
    LEq 1 1 (mass p 0 16) (mass p 0 8) ∧ LEq (mass p 0 16) (mass p 0 8) 2 1 := by
  have split : mass p 0 16 = mass p 0 8 + mass p 8 8 := splitMass p 8 8
  rw [split]
  exact scaleBounds hs (shiftBound ordered 8 (Nat.le_refl _))

theorem rank16Gap (hs : 0 < mass p 0 8) (hq : 0 < p 15) :
    Less (p 15) (mass p 0 16) (p 15) (mass p 0 8) := by
  have split : mass p 0 16 = mass p 0 8 + mass p 8 8 := splitMass p 8 8
  have tail : 0 < mass p 8 8 :=
    Nat.lt_of_lt_of_le hq (Nat.le_add_left (p 15) (mass p 8 7))
  rw [split]
  exact correctedLarger hs hq tail

-- Fixed first fifteen contributions have numerator m. Rank 16 supplies q * c.
theorem lastIncrement {q s c : Nat} (m : Nat) (hs : 0 < s) (hq : 0 < q) (hc : 0 < c) :
    Less m s (m + q * c) s :=
  ⟨hs, hs, Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (Nat.mul_pos hq hc) m) hs⟩

def coordinate (p c : Nat → Nat) (n : Nat) := mass (fun i => p i * c i) 0 n

theorem positiveCoordinate {c : Nat → Nat} (hs : 0 < mass p 0 8)
    (hq : 0 < p 15) (hc : 0 < c 15) :
    Less (coordinate p c 15) (mass p 0 8) (coordinate p c 16) (mass p 0 8) :=
  lastIncrement (coordinate p c 15) hs hq hc

theorem lastBounds (ordered : Ranked p) (hs : 0 < mass p 0 8) :
    LEq (p 15) (mass p 0 8) 1 8 ∧ LEq (p 15) (mass p 0 16) 1 16 := by
  have hu : 0 < mass p 0 16 := by
    have split : mass p 0 16 = mass p 0 8 + mass p 8 8 := splitMass p 8 8
    rw [split]
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  constructor
  · refine ⟨hs, by decide, ?_⟩
    rw [Nat.mul_comm, Nat.one_mul]
    exact lastLower ordered 8 (by decide)
  · refine ⟨hu, by decide, ?_⟩
    rw [Nat.mul_comm, Nat.one_mul]
    exact lastLower ordered 16 (Nat.le_refl _)

theorem flatMass (q n : Nat) : mass (fun _ => q) 0 n = n * q := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [mass, ih, Nat.succ_mul]

theorem equalRanks {q : Nat} (pos : 0 < q) :
    Eqv q (mass (fun _ => q) 0 8) 1 8 ∧ Eqv q (mass (fun _ => q) 0 16) 1 16 := by
  rw [flatMass, flatMass]
  constructor
  · refine ⟨Nat.mul_pos (by decide) pos, by decide, ?_⟩
    rw [Nat.one_mul, Nat.mul_comm]
  · refine ⟨Nat.mul_pos (by decide) pos, by decide, ?_⟩
    rw [Nat.one_mul, Nat.mul_comm]

def uniform (_ : Nat) := 1
def leftScore (i : Nat) := if i = 0 then 1 else 0
def rightScore (i : Nat) := if i = 15 then 2 else 0

-- Equal masses, rank 16 contributes (0,2). The first fifteen contribute
-- (1,0). The leading coordinate reverses despite a positive routing mass.
theorem oppositeExample :
    Ranked uniform ∧
    Less (coordinate uniform rightScore 15) (mass uniform 0 8)
         (coordinate uniform leftScore 15) (mass uniform 0 8) ∧
    Less (coordinate uniform leftScore 16) (mass uniform 0 8)
         (coordinate uniform rightScore 16) (mass uniform 0 8) := by
  refine ⟨fun _ _ _ _ => Nat.le_refl _, ?_⟩
  change Less 0 8 1 8 ∧ Less 1 8 2 8
  unfold Less
  decide

end Rank16

#print axioms Rank16.shiftBound
#print axioms Rank16.splitMass
#print axioms Rank16.lastLower
#print axioms Rank16.scaleBounds
#print axioms Rank16.mulAssoc
#print axioms Rank16.rescale
#print axioms Rank16.correctedLarger
#print axioms Rank16.orderedScale
#print axioms Rank16.rank16Gap
#print axioms Rank16.lastIncrement
#print axioms Rank16.positiveCoordinate
#print axioms Rank16.lastBounds
#print axioms Rank16.flatMass
#print axioms Rank16.equalRanks
#print axioms Rank16.oppositeExample
