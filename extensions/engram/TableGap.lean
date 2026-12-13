/-!
One fixed prefix and one vocabulary, for instance a finite token type.
The three natural-number score rows share a scale and a common offset.
z uses the reference state and table. y changes the state only. q uses
the same approximate state as y with a different static lookup table.
The bounds concern final scores. Establishing them from table entries
and the downstream computation is a separate obligation.
-/
namespace TableGap

variable {V : Type}

def Within (z y : V → Nat) (a : Nat) : Prop :=
  ∀ i, z i ≤ y i + a ∧ y i ≤ z i + a

def Wins (z : V → Nat) (w : V) : Prop :=
  ∀ j, j ≠ w → z j < z w

def Margin (z : V → Nat) (w : V) (d : Nat) : Prop :=
  ∀ j, j ≠ w → z j + 2 * d < z w

variable {z y q : V → Nat} {a b : Nat} {w : V}

theorem compose (zy : Within z y a) (yq : Within y q b) : Within z q (a + b) := by
  intro i
  constructor
  · have h := Nat.le_trans (zy i).1 (Nat.add_le_add_right (yq i).1 a)
    rw [Nat.add_assoc, Nat.add_comm b a] at h
    exact h
  · have h := Nat.le_trans (yq i).2 (Nat.add_le_add_right (zy i).2 b)
    rw [Nat.add_assoc] at h
    exact h

theorem preserve (zy : Within z y a) (yq : Within y q b)
    (gap : Margin z w (a + b)) : Wins q w := by
  intro j ne
  have both := compose zy yq
  have strict := gap j ne
  rw [Nat.two_mul, ← Nat.add_assoc] at strict
  have lo := Nat.add_le_add_right (both j).2 (a + b)
  exact Nat.lt_of_add_lt_add_right
    (Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le strict (both w).1))

/- The first token is false. Even y = z leaves the table term b = 1. -/
theorem tableFlip :
    let z : Bool → Nat := fun i => if i then 1 else 2
    let q : Bool → Nat := fun i => if i then 2 else 1
    Within z z 0 ∧ Within z q 1 ∧ Wins z false ∧ Margin z false 0 ∧
      Wins q true ∧ ¬ Wins q false := by
  intro z q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro i
    cases i
    · exact ⟨Nat.le_refl 2, Nat.le.step (Nat.le_succ 1)⟩
    · exact ⟨Nat.le.step (Nat.le_succ 1), Nat.le_refl 2⟩
  · intro j ne
    cases j
    · exact False.elim (ne rfl)
    · exact Nat.lt_succ_self 1
  · intro j ne
    cases j
    · exact False.elim (ne rfl)
    · exact Nat.lt_succ_self 1
  · intro j ne
    cases j
    · exact Nat.lt_succ_self 1
    · exact False.elim (ne rfl)
  · intro win
    exact Nat.not_lt_of_le (Nat.le_succ 1) (win true (fun e => Bool.false_ne_true e.symm))

/- Replacing the strict score test by a non-strict one permits a tie. -/
theorem equalityTie :
    let z : Bool → Nat := fun i => if i then 0 else 2
    let q : Bool → Nat := fun _ => 1
    Within z z 0 ∧ Within z q 1 ∧ Wins z false ∧ Margin z false 0 ∧
      z true + 2 * (0 + 1) = z false ∧ q true = q false ∧ ∀ i, ¬ Wins q i := by
  intro z q
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro i
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro i
    cases i
    · exact ⟨Nat.le_refl 2, Nat.le.step (Nat.le_succ 1)⟩
    · exact ⟨Nat.zero_le 2, Nat.le_refl 1⟩
  · intro j ne
    cases j
    · exact False.elim (ne rfl)
    · exact Nat.zero_lt_succ 1
  · intro j ne
    cases j
    · exact False.elim (ne rfl)
    · exact Nat.zero_lt_succ 1
  · intro i win
    cases i
    · exact Nat.lt_irrefl 1 (win true (fun e => Bool.false_ne_true e.symm))
    · exact Nat.lt_irrefl 1 (win false Bool.false_ne_true)

end TableGap
#print axioms TableGap.compose
#print axioms TableGap.preserve
#print axioms TableGap.tableFlip
#print axioms TableGap.equalityTie
