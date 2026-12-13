import PhotonRecGenPeano
import PhotonRecGenMargin

/-!
Exact robust greedy selection at a single decision.

Single out the proposed winner u and enumerate the other n candidates as
v 0, ..., v (n - 1). All scores and the radius ε are nonnegative integer
numerators in a common unit. Errors vary independently in the full box.
Robustness requires a strict win throughout that box, so a tie counts as
failure. The converse need not hold on a correlated subset of this box.
No statement here establishes a model error radius or a sampling guarantee.
-/

namespace PhotonRecGenRobust
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonRecGenMargin

/-- The two inequalities encode absolute error at most ε without subtraction. -/
def Inside (x ε a : Nat) : Prop := Le x (add a ε) ∧ Le a (add x ε)

/-- Truncated subtraction, computed by cancelling successors in pairs. -/
def lower : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => zero)
    (fun x ih => Nat.rec (motive := fun _ => Nat) (succ x) (fun k _ => ih k))

/-- Comparing the clipped lower endpoint to t is equivalent to comparing
the unperturbed score to t + ε. Both directions include clipping at zero. -/
theorem lowerOrder (x ε t : Nat) :
    (Le (lower x ε) t ↔ Le x (add t ε)) ∧
    (Strict t (lower x ε) ↔ Strict (add t ε) x) := by
  induction x generalizing ε with
  | zero => exact ⟨Iff.rfl, Iff.rfl⟩
  | succ x ih =>
    cases ε with
    | zero => exact ⟨Iff.rfl, Iff.rfl⟩
    | succ ε => exact ih ε

theorem lowerZero {x ε : Nat} (small : Le x ε) : lower x ε = zero := by
  induction x generalizing ε with
  | zero => rfl
  | succ x ih =>
    cases ε with
    | zero => exact False.elim small
    | succ ε => exact ih small

theorem endpoints (x ε : Nat) :
    Inside x ε (lower x ε) ∧ Inside x ε (add x ε) := by
  have offset (a : Nat) : Le a (add a ε) :=
    addMono (leRefl a) (show Le zero ε from True.intro)
  have low := (lowerOrder x ε x).1.mpr (offset x)
  exact ⟨⟨(lowerOrder x ε _).1.mp (leRefl _), leTrans low (offset x)⟩,
    ⟨leTrans (offset x) (offset _), leRefl _⟩⟩

def RobustPair (u v ε : Nat) : Prop :=
  ∀ a b, Inside u ε a → Inside v ε b → Strict b a

/-- A non-strict reference gap permits a concrete tie or reversal.
The same clipped winner works for all rivals simultaneously. -/
theorem badPair {u v ε : Nat} (h : Le u (add v (add ε ε))) :
    Inside u ε (lower u ε) ∧ Inside v ε (add v ε) ∧ Le (lower u ε) (add v ε) := by
  refine ⟨(endpoints u ε).1, (endpoints v ε).2, (lowerOrder u ε _).1.mpr ?_⟩
  rw [addAssoc]
  exact h

theorem pairIff (u v ε : Nat) :
    RobustPair u v ε ↔ Strict (add v (add ε ε)) u := by
  constructor
  · intro win
    have h := (lowerOrder u ε (add v ε)).2.mp
      (win _ _ (endpoints u ε).1 (endpoints v ε).2)
    rw [addAssoc] at h
    exact h
  · exact fun gap _ _ ha hb => pairwise ha.1 hb.2 gap

/-- An executable comparison of u with t. The result is true exactly when u > t. -/
def above : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih => Nat.rec (motive := fun _ => Bool) true (fun k _ => ih k))

theorem aboveSpec (u t : Nat) :
    (above u t = true ↔ Strict t u) ∧ (above u t = false ↔ Le u t) := by
  induction u generalizing t with
  | zero =>
    exact ⟨⟨fun h => (by cases h), fun h => False.elim h⟩,
      ⟨fun _ => True.intro, fun _ => rfl⟩⟩
  | succ u ih =>
    cases t with
    | zero =>
      exact ⟨⟨fun _ => True.intro, fun _ => rfl⟩,
        ⟨fun h => (by cases h), fun h => False.elim h⟩⟩
    | succ t => exact ih t

def checkPair (u v ε : Nat) : Bool := above u (add v (add ε ε))

theorem checkPairIff (u v ε : Nat) :
    checkPair u v ε = true ↔ RobustPair u v ε :=
  (aboveSpec u (add v (add ε ε))).1.trans (pairIff u v ε).symm

/-- Only the first n values of v and b are candidates. The distinguished
winner is separate, so no equality test on candidate identities is needed. -/
def Robust (u : Nat) (v : Nat → Nat) (n ε : Nat) : Prop :=
  ∀ (a : Nat) (b : Nat → Nat), Inside u ε a →
    (∀ j, Strict j n → Inside (v j) ε (b j)) →
    ∀ j, Strict j n → Strict (b j) a

def Gaps (u : Nat) (v : Nat → Nat) (n ε : Nat) : Prop :=
  ∀ j, Strict j n → Strict (add (v j) (add ε ε)) u

theorem robustIff (u : Nat) (v : Nat → Nat) (n ε : Nat) :
    Robust u v n ε ↔ Gaps u v n ε := by
  constructor
  · intro win j hj
    have h := (lowerOrder u ε (add (v j) ε)).2.mp
      (win (lower u ε) (fun i => add (v i) ε)
        (endpoints u ε).1 (fun i _ => (endpoints (v i) ε).2) j hj)
    rw [addAssoc] at h
    exact h
  · exact fun gaps _ _ ha hb j hj => pairwise ha.1 (hb j hj).2 (gaps j hj)

/-- Boolean scan over the n rivals. With no rivals the answer is true. -/
def check (u : Nat) (v : Nat → Nat) (n ε : Nat) : Bool :=
  Nat.rec true (fun j prev => checkPair u (v j) ε && prev) n

theorem indexCases {j n : Nat} (h : Le j n) : Strict j n ∨ j = n := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl True.intro
  | succ j ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      cases ih (n := n) h with
      | inl lt => exact Or.inl lt
      | inr eq => exact Or.inr (congrArg succ eq)

/-- The scan either certifies all margins or exhibits an in-range violation. -/
theorem scan (u : Nat) (v : Nat → Nat) (n ε : Nat) :
    (check u v n ε = true → Gaps u v n ε) ∧
    (check u v n ε = false → ∃ j, Strict j n ∧ Le u (add (v j) (add ε ε))) := by
  induction n with
  | zero => exact ⟨fun _ _ h => False.elim h, fun h => by cases h⟩
  | succ n ih =>
    have spec := aboveSpec u (add (v n) (add ε ε))
    have step : check u v (succ n) ε = (checkPair u (v n) ε && check u v n ε) := rfl
    rw [step]
    cases bit : checkPair u (v n) ε with
    | false =>
      exact ⟨fun h => (by cases h), fun _ => ⟨n, leRefl n, spec.2.mp bit⟩⟩
    | true =>
      constructor
      · intro ok j hj
        cases indexCases (j := j) (n := n) hj with
        | inl earlier => exact ih.1 ok j earlier
        | inr last =>
          rw [last]
          exact spec.1.mp bit
      · intro bad
        obtain ⟨j, hj, weak⟩ := ih.2 bad
        exact ⟨j, leTrans hj (leSucc n), weak⟩

/-- A rejection supplies one admissible table and a rival at least as high
as the proposed winner. No choice principle or negative existence is needed. -/
theorem rejectWitness {u : Nat} {v : Nat → Nat} {n ε : Nat}
    (bad : check u v n ε = false) :
    Inside u ε (lower u ε) ∧ (∀ i, Strict i n → Inside (v i) ε (add (v i) ε)) ∧
      ∃ j, Strict j n ∧ Le (lower u ε) (add (v j) ε) := by
  obtain ⟨j, hj, weak⟩ := (scan u v n ε).2 bad
  exact ⟨(endpoints u ε).1, fun i _ => (endpoints (v i) ε).2,
    j, hj, (badPair weak).2.2⟩

/-- Soundness and completeness for robust unique greedy selection. -/
theorem checkIff (u : Nat) (v : Nat → Nat) (n ε : Nat) :
    check u v n ε = true ↔ Robust u v n ε := by
  constructor
  · exact fun ok => (robustIff u v n ε).mpr ((scan u v n ε).1 ok)
  · intro win
    cases bit : check u v n ε with
    | true => rfl
    | false =>
      obtain ⟨ha, hb, j, hj, weak⟩ := rejectWitness bit
      have strict := win (lower u ε) (fun i => add (v i) ε) ha hb j hj
      exact False.elim (strictIrrefl _ (leTrans strict weak))

/-- info: 'PhotonRecGenRobust.lowerOrder' does not depend on any axioms -/
#guard_msgs in
#print axioms lowerOrder

/-- info: 'PhotonRecGenRobust.lowerZero' does not depend on any axioms -/
#guard_msgs in
#print axioms lowerZero

/-- info: 'PhotonRecGenRobust.endpoints' does not depend on any axioms -/
#guard_msgs in
#print axioms endpoints

/-- info: 'PhotonRecGenRobust.badPair' does not depend on any axioms -/
#guard_msgs in
#print axioms badPair

/-- info: 'PhotonRecGenRobust.pairIff' does not depend on any axioms -/
#guard_msgs in
#print axioms pairIff

/-- info: 'PhotonRecGenRobust.aboveSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms aboveSpec

/-- info: 'PhotonRecGenRobust.checkPairIff' does not depend on any axioms -/
#guard_msgs in
#print axioms checkPairIff

/-- info: 'PhotonRecGenRobust.robustIff' does not depend on any axioms -/
#guard_msgs in
#print axioms robustIff

/-- info: 'PhotonRecGenRobust.indexCases' does not depend on any axioms -/
#guard_msgs in
#print axioms indexCases

/-- info: 'PhotonRecGenRobust.scan' does not depend on any axioms -/
#guard_msgs in
#print axioms scan

/-- info: 'PhotonRecGenRobust.rejectWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms rejectWitness

/-- info: 'PhotonRecGenRobust.checkIff' does not depend on any axioms -/
#guard_msgs in
#print axioms checkIff

end PhotonRecGenRobust
