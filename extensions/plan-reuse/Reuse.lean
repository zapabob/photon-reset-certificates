import Placement

/-!
A cached placement is an ordered assignment and a claimed optimum. Labels
are stable semantic item identifiers supplied by the caller. A digest
may select a candidate but has no role in the correctness premises.
-/
namespace Reuse
open Placement

structure Problem (X : Type) where
  ids : List Nat
  allowed : X → Prop
  value : X → Nat

variable {X : Type} {old next : Problem X} {ids : List Nat} {x : X} {b : Nat}

def Certified (m : Problem X) (labels : List Nat) (a : X) (bound : Nat) : Prop :=
  labels = m.ids ∧ m.allowed a ∧ m.value a = bound ∧ ∀ y, m.allowed y → m.value y ≤ bound

def Same (m n : Problem X) : Prop :=
  m.ids = n.ids ∧ (∀ y, m.allowed y ↔ n.allowed y) ∧
  ∀ y, m.allowed y → m.value y = n.value y

theorem transport (same : Same old next) (ok : Certified old ids x b) :
    Certified next ids x b := by
  obtain ⟨labels, domain, equal⟩ := same
  obtain ⟨named, feasible, attained, upper⟩ := ok
  refine ⟨named.trans labels, (domain x).mp feasible,
          (equal x feasible).symm.trans attained, ?_⟩
  intro y hy
  have last := (domain y).mpr hy
  exact (equal y last) ▸ upper y last

theorem exactReuse (same : Same old next) :
    Certified old ids x b ↔ Certified next ids x b := by
  refine ⟨transport same, transport ?_⟩
  exact ⟨same.1.symm, fun y => (same.2.1 y).symm,
         fun y h => (same.2.2 y ((same.2.1 y).mpr h)).symm⟩

-- A weaker sufficient condition for reusing the action, with a fresh value.
-- Every surviving rival improves relative to x by at most zero.
theorem restrictedReuse (ok : Certified old ids x b)
    (labels : old.ids = next.ids)
    (keep : next.allowed x) (subset : ∀ y, next.allowed y → old.allowed y)
    (relative : ∀ y, next.allowed y →
      next.value y + old.value x ≤ old.value y + next.value x) :
    Certified next ids x (next.value x) := by
  obtain ⟨named, _, attained, upper⟩ := ok
  refine ⟨named.trans labels, keep, rfl, ?_⟩
  intro y hy
  have prior : old.value y ≤ old.value x := attained.symm ▸ upper y (subset y hy)
  have bound := Nat.le_trans (relative y hy) (Nat.add_le_add_right prior (next.value x))
  rw [Nat.add_comm (old.value x) (next.value x)] at bound
  exact cancel bound

-- Robustness to independent intervals of *current* plan scores. Ties
-- are allowed. Equality of actions is decidable here by explicit premise.
def revised (m : Problem X) (t : X → Nat) : Problem X :=
  ⟨m.ids, m.allowed, t⟩

theorem robustIff (m : Problem X) (x : X) (lo hi : X → Nat)
    (dec : ∀ y : X, Decidable (y = x)) (keep : m.allowed x)
    (consistent : ∀ y, m.allowed y → lo y ≤ hi y) :
    (∀ t : X → Nat, (∀ y, m.allowed y → lo y ≤ t y ∧ t y ≤ hi y) →
      Certified (revised m t) m.ids x (t x)) ↔
    (∀ y, m.allowed y → y ≠ x → hi y ≤ lo x) := by
  letI : ∀ y : X, Decidable (y = x) := dec
  constructor
  · intro all y hy ne
    let corner := fun z : X => if z = x then lo z else hi z
    have ok (z : X) (hz : m.allowed z) : lo z ≤ corner z ∧ corner z ≤ hi z := by
      unfold corner
      cases dec z with
      | isTrue e => rw [ite_eq_left e]; exact ⟨Nat.le_refl _, consistent z hz⟩
      | isFalse n => rw [ite_eq_right n]; exact ⟨consistent z hz, Nat.le_refl _⟩
    have bound : corner y ≤ corner x := (all corner ok).2.2.2 y hy
    unfold corner at bound
    rw [ite_eq_right ne, ite_eq_left rfl] at bound
    exact bound
  · intro separated t between
    refine ⟨rfl, keep, rfl, ?_⟩
    intro y hy
    cases dec y with
    | isTrue e => subst y; exact Nat.le_refl _
    | isFalse ne =>
      exact Nat.le_trans (between y hy).2
        (Nat.le_trans (separated y hy ne) (between x keep).1)

-- The two-placement budgets use the authoritative ordered Item list.
-- Claimed aggregate sizes and gains must be derivable via Place.
structure Plan where
  tiers : List Tier
  gpuSize : Nat
  ramSize : Nat
  gpuGain : Nat
  ramGain : Nat

def model (labels : List Nat) (items : List Item) (G R H F : Nat) : Problem Plan :=
  ⟨labels,
   fun a => labels.Nodup ∧ labels.length = items.length ∧
      Place items a.tiers a.gpuSize a.ramSize a.gpuGain a.ramGain ∧
      a.gpuSize ≤ G ∧ a.ramSize ≤ R,
   fun a => score H F a.gpuGain a.ramGain⟩

def ceiling (items : List Item) (G H F : Nat) :=
  H * total Item.gain items + F * dp items G

variable {items : List Item} {G R H F : Nat}

-- Independent of any saved value and any past certificate. Re-establish
-- feasibility, recompute gains and check against a valid current bound.
theorem revalidate {a : Plan}
    (feasible : (model ids items G R H F).allowed a)
    (attained : score H F a.gpuGain a.ramGain = ceiling items G H F) :
    Certified (model ids items G R H F) ids a (ceiling items G H F) := by
  refine ⟨rfl, feasible, attained, ?_⟩
  intro y hy
  obtain ⟨⟨_, pick⟩, sum⟩ := project hy.2.2.1
  change score H F y.gpuGain y.ramGain ≤ _
  rw [decompose]
  exact Nat.add_le_add (scale H sum) (scale F (dpBound pick hy.2.2.2.1))

theorem firstPlan {mask : List Bool} {w : Nat}
    (distinct : ids.Nodup) (aligned : ids.length = items.length)
    (winner : Pick items mask w (dp items G)) (fit : w ≤ G)
    (room : total Item.size items ≤ w + R) :
    ∃ r u, Certified (model ids items G R H F) ids
      ⟨complete mask, w, r, dp items G, u⟩ (ceiling items G H F) := by
  obtain ⟨r, u, layout, gpu, ram, scoreEq, _⟩ := twoTierOptimal H F R winner fit room
  exact ⟨r, u, revalidate ⟨distinct, aligned, layout, gpu, ram⟩ scoreEq⟩

-- Two abstract alternatives. False selects the first item and True the second.
-- A deliberately lossy key keeps the item count alone.
def toy (names : List Nat) (feasible : Bool → Prop) (second : Nat) : Problem Bool :=
  ⟨names, feasible, fun y => if y then second else 2⟩

def key (m : Problem Bool) := m.ids.length
def base := toy [0, 1] (fun _ => True) 1
def raised := toy [0, 1] (fun _ => True) 3

theorem baseWinner : Certified base [0, 1] false 2 := by
  refine ⟨rfl, True.intro, rfl, ?_⟩
  intro y _
  cases y with
  | false => exact Nat.le_refl 2
  | true => exact Nat.le_succ 1

theorem rivalWins : ¬ Certified raised [0, 1] false 2 :=
  fun ok => Nat.not_succ_le_self 2 (ok.2.2.2 true True.intro)

-- Values, feasibility and a count key agree. The old positions now
-- denote different items, so the identity-preserving receipt fails.
theorem reordered :
    let perm := toy [1, 0] (fun _ => True) 1
    Certified base [0, 1] false 2 ∧ key base = key perm ∧
    (∀ y, base.allowed y ↔ perm.allowed y) ∧ (∀ y, base.value y = perm.value y) ∧
    ¬ Certified perm [0, 1] false 2 :=
  ⟨baseWinner, rfl, fun _ => Iff.rfl, fun _ => rfl,
    fun ok => Nat.ne_of_lt (Nat.lt_succ_self 0) (List.cons.inj ok.1).1⟩

theorem largerSet :
    let small := toy [0, 1] (fun y => y = false) 3
    Certified small [0, 1] false 2 ∧ small.ids = raised.ids ∧
    (∀ y, small.value y = raised.value y) ∧ raised.allowed false ∧
    ¬ Certified raised [0, 1] false 2 := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, rfl, fun _ => rfl, True.intro, rivalWins⟩
  intro y hy
  change y = false at hy
  subst y
  exact Nat.le_refl 2

theorem scoreDrift :
    Certified base [0, 1] false 2 ∧ base.ids = raised.ids ∧ key base = key raised ∧
    (∀ y, base.allowed y ↔ raised.allowed y) ∧ base.value false = raised.value false ∧
    ¬ Certified raised [0, 1] false 2 :=
  ⟨baseWinner, rfl, rfl, fun _ => Iff.rfl, rfl, rivalWins⟩

-- Even identical inputs do not authenticate an altered result.
theorem changedPlan :
    Same base base ∧ Certified base [0, 1] false 2 ∧
    ¬ Certified base [0, 1] true 1 :=
  ⟨⟨rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩, baseWinner,
    fun ok => Nat.not_succ_le_self 1 (ok.2.2.2 false True.intro)⟩

#print axioms transport
#print axioms exactReuse
#print axioms restrictedReuse
#print axioms robustIff
#print axioms revalidate
#print axioms firstPlan
#print axioms baseWinner
#print axioms rivalWins
#print axioms reordered
#print axioms largerSet
#print axioms scoreDrift
#print axioms changedPlan
end Reuse
