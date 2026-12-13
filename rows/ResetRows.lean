/- The order on choices records time, not the order on radii.
   Include "never" in the choice type, before every paid action. -/
namespace ResetRows
universe u v
variable {E : Type u} {I : Type v}

def Lower (le : E → E → Prop) (S : E → Prop) : Prop :=
  ∀ a b, le a b → S b → S a

def Stable (le : E → E → Prop) (earlier : I → I → Prop)
    (x : I → E) (now : I) : Prop :=
  ∀ S : E → Prop, Lower le S → S (x now) →
    ∀ i j, earlier i j → S (x i) → S (x j)

def Alternative (le : E → E → Prop) (earlier : I → I → Prop)
    (x : I → E) (now : I) : Prop :=
  ∀ i j, earlier i j → le (x j) (x i) ∨ le (x j) (x now)

theorem rowCriterion (le : E → E → Prop)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (earlier : I → I → Prop) (x : I → E) (now : I) :
    Stable le earlier x now ↔ Alternative le earlier x now := by
  constructor
  · intro h i j hij
    let S := fun z => le z (x i) ∨ le z (x now)
    have down : Lower le S := by
      intro a b ab hb
      cases hb with
      | inl bi => exact Or.inl (trans a b (x i) ab bi)
      | inr bt => exact Or.inr (trans a b (x now) ab bt)
    exact h S down (Or.inr (refl (x now))) i j hij (Or.inl (refl (x i)))
  · intro h S down safe i j hij accepted
    cases h i j hij with
    | inl ji => exact down (x j) (x i) ji accepted
    | inr jt => exact down (x j) (x now) jt safe

/-- With never as a least option, a successful baseline stays successful. -/
theorem baseline (le : E → E → Prop) (earlier : I → I → Prop)
    (x : I → E) (now never : I) (first : ∀ i, earlier never i ∨ i = never)
    (h : Stable le earlier x now) (S : E → Prop) (down : Lower le S)
    (safe : S (x now)) (ok : S (x never)) (j : I) : S (x j) := by
  cases first j with
  | inl hj => exact h S down safe never j hj ok
  | inr e => exact e.symm ▸ ok

/-- The alternatives imply that testing only the last chosen option
    is equivalent to the existence of any chosen accepted option.
    One may include the free never option in chosen on every row. -/
theorem lastIffHit (le : E → E → Prop) (earlier : I → I → Prop)
    (x : I → E) (now : I) (h : Stable le earlier x now)
    (S : E → Prop) (down : Lower le S) (safe : S (x now))
    (chosen : I → Prop) (last : I) (picked : chosen last)
    (latest : ∀ i, chosen i → earlier i last ∨ i = last) :
    S (x last) ↔ ∃ i, chosen i ∧ S (x i) := by
  constructor
  · intro ok
    exact ⟨last, picked, ok⟩
  · intro hit
    obtain ⟨i, hi, ok⟩ := hit
    cases latest i hi with
    | inl ih => exact h S down safe i last ih ok
    | inr e => exact e ▸ ok


/-- Two decisions. False means no action, so false,false is the free
    baseline; true,false pays for time zero. Both updates are identities. -/
def r0 (a : Bool) : Nat := if a then 0 else 2
def r1 (a b : Bool) : Nat := if b then 1 else r0 a
def cost (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 1 else 0)
def feasible (a b : Bool) : Prop := r0 a ≤ 2 ∧ r1 a b ≤ 1
def g0 : Bool := decide (2 < r0 false)
def g1 : Bool := decide (1 < r0 g0)

theorem alternatives :
    r0 true ≤ r0 false ∧
    (r1 true false ≤ r1 false false ∨ r1 true false ≤ 1) ∧
    (r1 false true ≤ r1 false false ∨ r1 false true ≤ 1) ∧
    (r1 false true ≤ r1 true false ∨ r1 false true ≤ 1) := by decide

theorem count_min :
    feasible g0 g1 ∧ ∀ a b, feasible a b → cost g0 g1 ≤ cost a b := by
  constructor
  · unfold feasible
    decide
  · intro a b
    unfold feasible
    cases a <;> cases b <;> decide

theorem tie_radius_fails :
    g0 = false ∧ g1 = true ∧ feasible true false ∧
    cost g0 g1 = cost true false ∧ r1 true false < r1 g0 g1 := by
  unfold feasible
  decide

#print axioms alternatives
#print axioms count_min
#print axioms tie_radius_fails
#print axioms rowCriterion
#print axioms baseline
#print axioms lastIffHit
end ResetRows
