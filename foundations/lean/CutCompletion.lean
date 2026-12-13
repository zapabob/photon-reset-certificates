import OrderIntervalCover

/-!
Dependency boundary: the base is a nonempty unbounded dense strict linear
order (intended example: rationals). We use its nonempty, proper, rounded
lower sets. Inclusion is a preorder; no extensional equality of sets is
needed. The case split is an explicit input. The supremum construction
is by union and is not an appeal to real completeness.
-/

namespace CutCompletion
open OrderIntervalCover
universe u v
variable {Q : Type u}

structure Base (Q : Type u) where
  lt : Q → Q → Prop
  seed : Q
  irrefl : ∀ x, lt x x → False
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  cmp : ∀ x y, lt x y ∨ x = y ∨ lt y x
  pred : ∀ x, ∃ y, lt y x
  next : ∀ x, ∃ y, lt x y
  dense : ∀ {x y}, lt x y → ∃ z, lt x z ∧ lt z y

structure Cut (q : Base Q) where
  holds : Q → Prop
  inhabited : ∃ x, holds x
  proper : ∃ x, ¬ holds x
  lower : ∀ {x y}, q.lt x y → holds y → holds x
  rounded : ∀ {x}, holds x → ∃ y, holds y ∧ q.lt x y

variable {q : Base Q}

def Inc (a b : Cut q) : Prop := ∀ z, a.holds z → b.holds z

def Before (a b : Cut q) : Prop := ∃ z, b.holds z ∧ ¬ a.holds z

def principal (q : Base Q) (x : Q) : Cut q where
  holds z := q.lt z x
  inhabited := q.pred x
  proper := ⟨x, q.irrefl x⟩
  lower := fun h k => q.trans h k
  rounded := by
    intro z hz
    obtain ⟨y, h, k⟩ := q.dense hz
    exact ⟨y, k, h⟩

theorem straddles {a : Cut q} {x y : Q} (h : a.holds x) (k : ¬ a.holds y) :
    q.lt x y := by
  cases q.cmp x y with
  | inl l => exact l
  | inr r =>
    cases r with
    | inl e => exact False.elim (k (e ▸ h))
    | inr g => exact False.elim (k (a.lower g h))

theorem beforeInc {a b : Cut q} (h : Before a b) : Inc a b := by
  obtain ⟨y, hy, ny⟩ := h
  exact fun _ hx => b.lower (straddles hx ny) hy

theorem principalOrder {x y : Q} :
    Before (principal q x) (principal q y) ↔ q.lt x y := by
  constructor
  · intro h
    obtain ⟨z, hy, hx⟩ := h
    cases q.cmp x z with
    | inl l => exact q.trans l hy
    | inr r =>
      cases r with
      | inl eq => exact eq.symm ▸ (show q.lt z y from hy)
      | inr g => exact False.elim (hx g)
  · intro h
    exact ⟨x, h, q.irrefl x⟩

theorem principalBetween {a b : Cut q} (h : Before a b) :
    ∃ x, Before a (principal q x) ∧ Before (principal q x) b := by
  obtain ⟨y, hy, ny⟩ := h
  obtain ⟨x, hx, yx⟩ := b.rounded hy
  exact ⟨x, ⟨y, yx, ny⟩, ⟨x, hx, q.irrefl x⟩⟩

theorem comparable (em : ∀ P : Prop, P ∨ ¬ P) (a b : Cut q) :
    Inc a b ∨ Before b a := by
  cases em (Before b a) with
  | inl lt => exact Or.inr lt
  | inr n =>
    apply Or.inl
    intro z hz
    cases em (b.holds z) with
    | inl hb => exact hb
    | inr nb => exact False.elim (n ⟨z, hz, nb⟩)

def order (q : Base Q) (em : ∀ P : Prop, P ∨ ¬ P) : OrderData (Cut q) where
  le := Inc
  lt := Before
  refl := fun _ _ h => h
  trans := fun h k x hx => k x (h x hx)
  weaken := beforeInc
  irrefl := by
    intro a h
    obtain ⟨x, hx, nx⟩ := h
    exact nx hx
  leLt := by
    intro a b c ab bc
    obtain ⟨x, hx, nx⟩ := bc
    exact ⟨x, hx, fun k => nx (ab x k)⟩
  ltLe := by
    intro a b c ab bc
    obtain ⟨x, hx, nx⟩ := ab
    exact ⟨x, bc x hx, nx⟩
  split := comparable em
  dense := by
    intro a b h
    obtain ⟨x, h1, h2⟩ := principalBetween h
    exact ⟨principal q x, h1, h2⟩

def unionCut (S : Cut q → Prop) (hne : ∃ a, S a)
    (hub : ∃ z, ∀ x, S x → Inc x z) : Cut q where
  holds r := ∃ x, S x ∧ x.holds r
  inhabited := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨t, ht⟩ := a.inhabited
    exact ⟨t, a, ha, ht⟩
  proper := by
    obtain ⟨z, hz⟩ := hub
    obtain ⟨r, hr⟩ := z.proper
    refine ⟨r, ?_⟩
    intro h
    obtain ⟨x, hx, k⟩ := h
    exact hr (hz x hx r k)
  lower := by
    intro u v huv h
    obtain ⟨x, hx, k⟩ := h
    exact ⟨x, hx, x.lower huv k⟩
  rounded := by
    intro u h
    obtain ⟨x, hx, k⟩ := h
    obtain ⟨v, hv, uv⟩ := x.rounded k
    exact ⟨v, ⟨x, hx, hv⟩, uv⟩

theorem unionLeast (S : Cut q → Prop) (hne : ∃ a, S a)
    (hub : ∃ z, ∀ x, S x → Inc x z) (z : Cut q) (hz : ∀ x, S x → Inc x z) :
    Inc (unionCut S hne hub) z := by
  intro r hr
  obtain ⟨x, hx, k⟩ := hr
  exact hz x hx r k

theorem orderComplete (q : Base Q) (em : ∀ P : Prop, P ∨ ¬ P) :
    Complete (order q em) := by
  intro S hne hub
  refine ⟨unionCut S hne hub, ?_, ?_⟩
  · intro x hx r hr
    exact ⟨x, hx, hr⟩
  · intro l hl
    change Before l (unionCut S hne hub) at hl
    obtain ⟨r, ⟨x, hx, hr⟩, nl⟩ := hl
    exact ⟨x, hx, r, hr, nl⟩

theorem finiteCoverOfCuts {I : Type v} (q : Base Q)
    (em : ∀ P : Prop, P ∨ ¬ P) {a b : Cut q} (ab : Inc a b)
    (U : I → Cut q → Prop) (cover : NeighborhoodCover (order q em) a b U) :
    FiniteSubcover (order q em) a b U :=
  finiteSubcover (order q em) (orderComplete q em) ab U cover

#print axioms finiteCoverOfCuts
#print axioms straddles
#print axioms beforeInc
#print axioms principalOrder
#print axioms principalBetween
#print axioms comparable
#print axioms unionLeast
#print axioms orderComplete

end CutCompletion
