/- Finite last-reset interfaces. Time s has paid code s+1, never has code 0.
   The caller supplies the horizon through the row index type and an attained
   least feasible code for each row. No decidability of predicates is assumed. -/
namespace Reachable
variable {P T : Type} (inc : P → P → Prop) (last : P → T → Nat)
    (cap : T → Nat) (A : T → Nat → Prop) (m : T → Nat)
def Feasible (p : P) := ∀ t, A t (last p t)
def Closed := ∀ p q, inc p q → Feasible last A p → Feasible last A q
def Tail := ∀ t j, m t ≤ j → j ≤ cap t → A t j

theorem reachableIff
    (bounded : ∀ p t, last p t ≤ cap t)
    (monotone : ∀ p q, inc p q → ∀ t, last p t ≤ last q t)
    (insert : ∀ p t j, last p t < j → j ≤ cap t →
      ∃ q, inc p q ∧ last q t = j)
    (attained : ∀ t, ∃ p, Feasible last A p ∧ last p t = m t)
    (least : ∀ p, Feasible last A p → ∀ t, m t ≤ last p t) :
    Closed inc last A ↔ Tail cap A m := by
  constructor
  · intro up t j lo hi
    obtain ⟨p, hp, eq⟩ := attained t
    cases Nat.eq_or_lt_of_le lo with
    | inl e => exact (eq.trans e) ▸ hp t
    | inr lt =>
      obtain ⟨q, sub, hq⟩ := insert p t j (eq.symm ▸ lt) hi
      exact hq ▸ up p q sub hp t
  · intro tail p q sub hp t
    exact tail t (last q t) (Nat.le_trans (least p hp t) (monotone p q sub t)) (bounded q t)

theorem policyIff
    (bounded : ∀ p t, last p t ≤ cap t)
    (least : ∀ p, Feasible last A p → ∀ t, m t ≤ last p t)
    (tail : Tail cap A m) (p : P) :
    Feasible last A p ↔ ∀ t, m t ≤ last p t := by
  constructor
  · exact least p
  · intro hits t
    exact tail t _ (hits t) (bounded p t)

#print axioms reachableIff
#print axioms policyIff
end Reachable
