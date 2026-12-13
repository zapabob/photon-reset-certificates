/-!
Abstract placement problem in natural-number units. Each list position
has a size and a nonnegative weighted gain. Masks distinguish equal items.
The capacity DP is a mathematical recurrence; no implementation, memory
overhead, calibration or throughput claim follows from these proofs.
-/
namespace Placement

structure Item where
  size : Nat
  gain : Nat

inductive Pick : List Item → List Bool → Nat → Nat → Prop where
  | nil : Pick [] [] 0 0
  | skip {xs bs w p} (i : Item) : Pick xs bs w p → Pick (i :: xs) (false :: bs) w p
  | take {xs bs w p} (i : Item) : Pick xs bs w p →
      Pick (i :: xs) (true :: bs) (w + i.size) (p + i.gain)

def better (a b : Nat) := if a ≤ b then b else a

def advance (i : Item) (rest : Nat → Nat) (cap : Nat) : Nat :=
  if i.size ≤ cap then better (rest cap) (rest (cap - i.size) + i.gain)
  else rest cap

def dp (xs : List Item) : Nat → Nat := xs.foldr advance (fun _ => 0)

variable {xs : List Item} {bs : List Bool} {w p cap : Nat}

-- The following small arithmetic lemmas use natural induction.
theorem restore {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem cancel {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih (Nat.le_of_succ_le_succ h)

theorem addFits {a b c : Nat} (small : b ≤ c) (fit : a ≤ c - b) :
    a + b ≤ c :=
  Nat.le_trans (Nat.add_le_add_right fit b) (Nat.le_of_eq (restore small))

theorem splitFits {a b c : Nat} (fit : a + b ≤ c) :
    b ≤ c ∧ a ≤ c - b := by
  have small := Nat.le_trans (Nat.le_add_left b a) fit
  refine ⟨small, cancel (b := b) ?_⟩
  rw [restore small]
  exact fit

theorem betterSpec (a b : Nat) :
    a ≤ better a b ∧ b ≤ better a b ∧ (better a b = a ∨ better a b = b) := by
  unfold better
  cases Nat.decLe a b with
  | isTrue h =>
    rw [ite_eq_left h]
    exact ⟨h, Nat.le_refl _, .inr rfl⟩
  | isFalse ne =>
    rw [ite_eq_right ne]
    exact ⟨Nat.le_refl _, (Nat.le_total a b).resolve_left ne, .inl rfl⟩

theorem dpBound (pick : Pick xs bs w p) (fit : w ≤ cap) : p ≤ dp xs cap := by
  induction pick generalizing cap with
  | nil => exact Nat.le_refl 0
  | @skip ys _ _ _ i _ ih =>
    change _ ≤ advance i (dp ys) cap
    unfold advance
    cases Nat.decLe i.size cap with
    | isFalse no => rw [ite_eq_right no]; exact ih fit
    | isTrue ok =>
      rw [ite_eq_left ok]
      exact Nat.le_trans (ih fit) (betterSpec _ _).1
  | @take ys _ _ _ i _ ih =>
    obtain ⟨ok, tail⟩ := splitFits fit
    change _ ≤ advance i (dp ys) cap
    unfold advance
    rw [ite_eq_left ok]
    exact Nat.le_trans (Nat.add_le_add_right (ih tail) _) (betterSpec _ _).2.1

theorem dpAttained (xs : List Item) (cap : Nat) :
    ∃ bs w, Pick xs bs w (dp xs cap) ∧ w ≤ cap := by
  induction xs generalizing cap with
  | nil => exact ⟨[], 0, .nil, Nat.zero_le _⟩
  | cons i ys ih =>
    obtain ⟨bs, w, pick, fit⟩ := ih cap
    change ∃ b v, Pick (i :: ys) b v (advance i (dp ys) cap) ∧ v ≤ cap
    unfold advance
    cases Nat.decLe i.size cap with
    | isFalse no =>
      rw [ite_eq_right no]
      exact ⟨_, _, .skip i pick, fit⟩
    | isTrue ok =>
      rw [ite_eq_left ok]
      cases (betterSpec (dp ys cap) (dp ys (cap - i.size) + i.gain)).2.2 with
      | inl left =>
        rw [left]
        exact ⟨_, _, .skip i pick, fit⟩
      | inr right =>
        obtain ⟨bits, u, sub, room⟩ := ih (cap - i.size)
        rw [right]
        exact ⟨_, _, .take i sub, addFits ok room⟩

theorem dpExact (xs : List Item) (cap : Nat) :
    (∃ bs w, Pick xs bs w (dp xs cap) ∧ w ≤ cap) ∧
    ∀ bs w p, Pick xs bs w p → w ≤ cap → p ≤ dp xs cap :=
  ⟨dpAttained xs cap, fun _ _ _ => dpBound⟩

inductive Tier where
  | gpu | ram | file

-- The four natural indices are GPU size, RAM size, GPU gain and RAM gain.
inductive Place : List Item → List Tier → Nat → Nat → Nat → Nat → Prop where
  | nil : Place [] [] 0 0 0 0
  | gpu {ys ts g r v u} (i : Item) : Place ys ts g r v u →
      Place (i :: ys) (.gpu :: ts) (g+i.size) r (v+i.gain) u
  | ram {ys ts g r v u} (i : Item) : Place ys ts g r v u →
      Place (i :: ys) (.ram :: ts) g (r+i.size) v (u+i.gain)
  | file {ys ts g r v u} (i : Item) : Place ys ts g r v u →
      Place (i :: ys) (.file :: ts) g r v u

def total (f : Item → Nat) (xs : List Item) := xs.foldr (fun i a => a + f i) 0
def complete (bs : List Bool) := bs.map (fun b => if b then Tier.gpu else Tier.ram)

theorem complement (pick : Pick xs bs w p) :
    ∃ r u, Place xs (complete bs) w r p u ∧
      w + r = total Item.size xs ∧ p + u = total Item.gain xs := by
  induction pick with
  | nil => exact ⟨0, 0, .nil, rfl, rfl⟩
  | @skip ys bits g v i _ ih =>
    obtain ⟨r, u, place, sizes, gains⟩ := ih
    refine ⟨r+i.size, u+i.gain, .ram i place, ?_, ?_⟩
    · rw [← Nat.add_assoc, sizes]; rfl
    · rw [← Nat.add_assoc, gains]; rfl
  | @take ys bits g v i _ ih =>
    obtain ⟨r, u, place, sizes, gains⟩ := ih
    refine ⟨r, u, .gpu i place, ?_, ?_⟩
    · rw [Nat.add_right_comm, sizes]; rfl
    · rw [Nat.add_right_comm, gains]; rfl

theorem project {ts : List Tier} {g r v u : Nat} (layout : Place xs ts g r v u) :
    (∃ mask, Pick xs mask g v) ∧ v + u ≤ total Item.gain xs := by
  induction layout with
  | nil => exact ⟨⟨[], .nil⟩, Nat.le_refl 0⟩
  | gpu i _ ih =>
    obtain ⟨⟨_, pick⟩, bound⟩ := ih
    refine ⟨⟨_, .take i pick⟩, ?_⟩
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right bound i.gain
  | ram i _ ih =>
    obtain ⟨⟨_, pick⟩, bound⟩ := ih
    refine ⟨⟨_, .skip i pick⟩, ?_⟩
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right bound i.gain
  | file i _ ih =>
    obtain ⟨⟨_, pick⟩, bound⟩ := ih
    exact ⟨⟨_, .skip i pick⟩, Nat.le_trans bound (Nat.le_add_right _ i.gain)⟩

def score (H F v u : Nat) := (H + F) * v + H * u

theorem distribute (a b c : Nat) : (a+b)*c = a*c + b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a+b)*c + (a+b) = a*c + a + (b*c + b)
    rw [ih, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (b*c) a b]

theorem decompose (H F v u : Nat) : score H F v u = H*(v+u) + F*v := by
  unfold score
  rw [distribute, Nat.add_right_comm, Nat.mul_add]

theorem scale (k : Nat) {a b : Nat} (h : a ≤ b) : k*a ≤ k*b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ k)

-- The complement must fit for the chosen mask. Other maximizers with
-- the same gain can have different sizes.
theorem twoTierOptimal (H F ramCap : Nat) (winner : Pick xs bs w (dp xs cap))
    (fit : w ≤ cap) (room : total Item.size xs ≤ w + ramCap) :
    ∃ r u, Place xs (complete bs) w r (dp xs cap) u ∧ w ≤ cap ∧ r ≤ ramCap ∧
      score H F (dp xs cap) u = H * total Item.gain xs + F * dp xs cap ∧
      ∀ ts g t v y, Place xs ts g t v y → g ≤ cap → t ≤ ramCap →
        score H F v y ≤ score H F (dp xs cap) u := by
  obtain ⟨r, u, layout, sizes, gains⟩ := complement winner
  have used : w + r ≤ w + ramCap := Nat.le_trans (Nat.le_of_eq sizes) room
  rw [Nat.add_comm w r, Nat.add_comm w ramCap] at used
  have bound : score H F (dp xs cap) u = H * total Item.gain xs + F * dp xs cap := by
    rw [decompose, gains]
  refine ⟨r, u, layout, fit, cancel used, bound, ?_⟩
  intro ts g t v y alternative gpuFits _
  obtain ⟨⟨_, alt⟩, sum⟩ := project alternative
  rw [bound, decompose]
  exact Nat.add_le_add (scale H sum) (scale F (dpBound alt gpuFits))

#print axioms restore
#print axioms cancel
#print axioms addFits
#print axioms splitFits
#print axioms betterSpec
#print axioms dpBound
#print axioms dpAttained
#print axioms dpExact
#print axioms complement
#print axioms project
#print axioms distribute
#print axioms decompose
#print axioms scale
#print axioms twoTierOptimal
end Placement
