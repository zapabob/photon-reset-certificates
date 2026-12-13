import OrderIntervalCover

/-!
Logical strength of the positive supremum hypothesis on all predicates.
The proof uses the order split and a strict pair. Density is not used.
-/

namespace CompletenessStrength

open OrderIntervalCover

universe u
variable {A : Type u}

/-- On a nontrivial order, a positively approximable supremum for every
inhabited bounded predicate implies excluded middle. -/
theorem excludedMiddleOfComplete (o : OrderData A) (complete : Complete o)
    {a b : A} (ab : o.lt a b) (P : Prop) : P ∨ ¬ P := by
  let S : A → Prop := fun x => o.le x a ∨ (P ∧ o.le x b)
  have sa : S a := Or.inl (o.refl a)
  have ub : Upper o S b := by
    intro x sx
    cases sx with
    | inl xa => exact o.trans xa (o.weaken ab)
    | inr px => exact px.2
  obtain ⟨c, sup⟩ := complete S ⟨a, sa⟩ ⟨b, ub⟩
  cases o.split c a with
  | inl ca =>
    apply Or.inr
    intro hp
    have sb : S b := Or.inr ⟨hp, o.refl b⟩
    exact o.irrefl a (o.ltLe ab (o.trans (sup.1 b sb) ca))
  | inr ac =>
    obtain ⟨x, sx, ax⟩ := sup.2 a ac
    cases sx with
    | inl xa => exact False.elim (o.irrefl a (o.ltLe ax xa))
    | inr px => exact Or.inl px.1

/-- info: 'CompletenessStrength.excludedMiddleOfComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms excludedMiddleOfComplete

end CompletenessStrength
