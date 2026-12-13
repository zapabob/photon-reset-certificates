import OrderIntervalCover
import CutCompletion

/-!
Extensional comparison of cuts by mutual inclusion. A family may use
different representatives on either side. No point identification,
functional extensionality or quotient construction is needed.
-/

namespace CutRespect
open CutCompletion
universe u
variable {Q : Type u} {q : Base Q}

def Same (a b : Cut q) : Prop := Inc a b ∧ Inc b a

theorem sameRefl (a : Cut q) : Same a a :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem sameSymm {a b : Cut q} (h : Same a b) : Same b a :=
  ⟨h.2, h.1⟩

theorem sameTrans {a b c : Cut q} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨fun z h => bc.1 z (ab.1 z h), fun z h => ab.2 z (bc.2 z h)⟩

theorem sameIffHolds (a b : Cut q) :
    Same a b ↔ ∀ z, a.holds z ↔ b.holds z :=
  ⟨fun h z => ⟨h.1 z, h.2 z⟩, fun h => ⟨fun z => (h z).mp, fun z => (h z).mpr⟩⟩

theorem incCongr {a a' b b' : Cut q} (ha : Same a a') (hb : Same b b') :
    Inc a b ↔ Inc a' b' :=
  ⟨fun h z hz => hb.1 z (h z (ha.2 z hz)), fun h z hz => hb.2 z (h z (ha.1 z hz))⟩

theorem beforeCongr {a a' b b' : Cut q} (ha : Same a a') (hb : Same b b') :
    Before a b ↔ Before a' b' := by
  constructor
  · intro h
    obtain ⟨z, yes, no⟩ := h
    exact ⟨z, hb.1 z yes, fun member => no (ha.2 z member)⟩
  · intro h
    obtain ⟨z, yes, no⟩ := h
    exact ⟨z, hb.2 z yes, fun member => no (ha.1 z member)⟩

/-- Correspondence is required only up to mutual inclusion, in each
direction. No matching function or bijection is assumed. -/
theorem unionCutCongr {S T : Cut q → Prop}
    (sne : ∃ a, S a) (sub : ∃ z, ∀ a, S a → Inc a z)
    (tne : ∃ b, T b) (tub : ∃ z, ∀ b, T b → Inc b z)
    (st : ∀ a, S a → ∃ b, T b ∧ Same a b)
    (ts : ∀ b, T b → ∃ a, S a ∧ Same b a) :
    Same (unionCut S sne sub) (unionCut T tne tub) := by
  constructor
  · intro z h
    obtain ⟨a, member, yes⟩ := h
    obtain ⟨b, other, same⟩ := st a member
    exact ⟨b, other, same.1 z yes⟩
  · intro z h
    obtain ⟨b, member, yes⟩ := h
    obtain ⟨a, other, same⟩ := ts b member
    exact ⟨a, other, same.1 z yes⟩

theorem principalCongr {x y : Q} (h : ∀ z, q.lt z x ↔ q.lt z y) :
    Same (principal q x) (principal q y) :=
  (sameIffHolds _ _).mpr h

/-- The embedding reflects equality of base points even though the
conclusion about cuts uses only mutual inclusion. -/
theorem principalSameIff (q : Base Q) (x y : Q) :
    Same (principal q x) (principal q y) ↔ x = y := by
  constructor
  · intro h
    cases q.cmp x y with
    | inl lt => exact False.elim (q.irrefl x (h.2 x lt))
    | inr rest =>
      cases rest with
      | inl eq => exact eq
      | inr gt => exact False.elim (q.irrefl y (h.1 y gt))
  · intro eq
    cases eq
    exact sameRefl _

/-- info: 'CutRespect.sameRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms sameRefl

/-- info: 'CutRespect.sameSymm' does not depend on any axioms -/
#guard_msgs in
#print axioms sameSymm

/-- info: 'CutRespect.sameTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms sameTrans

/-- info: 'CutRespect.sameIffHolds' does not depend on any axioms -/
#guard_msgs in
#print axioms sameIffHolds

/-- info: 'CutRespect.incCongr' does not depend on any axioms -/
#guard_msgs in
#print axioms incCongr

/-- info: 'CutRespect.beforeCongr' does not depend on any axioms -/
#guard_msgs in
#print axioms beforeCongr

/-- info: 'CutRespect.unionCutCongr' does not depend on any axioms -/
#guard_msgs in
#print axioms unionCutCongr

/-- info: 'CutRespect.principalCongr' does not depend on any axioms -/
#guard_msgs in
#print axioms principalCongr

/-- info: 'CutRespect.principalSameIff' does not depend on any axioms -/
#guard_msgs in
#print axioms principalSameIff

end CutRespect
