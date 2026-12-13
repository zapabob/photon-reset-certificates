import PhotonRecGenRobust

/-!
A finite sequence of decisions on fixed reference prefixes. At time t the
reference winner has score u t and the n t other candidates have scores
v t j. The radius err t is expressed in the same units. The allowed score
tables form the full product over times and candidates. Later entries are
counterfactual scores on reference prefixes after an earlier divergence.

A successful check suffices on every subset of this product. An admissible
corner witnessing rejection may be unreachable for a correlated model.
-/

namespace PhotonRecGenTrace
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonRecGenMargin
open PhotonRecGenRobust

/-- Preserve an earlier failure, otherwise record a failure at i. -/
def record (i : Nat) (bit : Bool) : Option Nat → Option Nat
  | some j => some j
  | none => if bit then none else some i

def firstFalse (test : Nat → Bool) (N : Nat) : Option Nat :=
  Nat.rec none (fun i prev => record i (test i) prev) N

def AllPass (test : Nat → Bool) (N : Nat) : Prop :=
  ∀ i, Strict i N → test i = true

/-- The same finite search serves both time indices and rival indices. -/
theorem search (test : Nat → Bool) (N : Nat) :
    (firstFalse test N = none → AllPass test N) ∧
    (∀ j, firstFalse test N = some j →
      Strict j N ∧ test j = false ∧ AllPass test j) := by
  induction N with
  | zero => exact ⟨fun _ _ h => False.elim h, fun _ h => by cases h⟩
  | succ N ih =>
    have step : firstFalse test (succ N) = record N (test N) (firstFalse test N) := rfl
    rw [step]
    cases prev : firstFalse test N with
    | some k =>
      have h := ih.2 k prev
      constructor
      · intro impossible
        cases impossible
      · intro j eq
        change some k = some j at eq
        cases eq
        exact ⟨leTrans h.1 (leSucc N), h.2⟩
    | none =>
      have earlier := ih.1 prev
      cases bit : test N with
      | false =>
        constructor
        · intro impossible
          cases impossible
        · intro j eq
          change some N = some j at eq
          cases eq
          exact ⟨leRefl N, bit, earlier⟩
      | true =>
        constructor
        · intro _ j hj
          cases indexCases (j := j) (n := N) hj with
          | inl before => exact earlier j before
          | inr last =>
            rw [last]
            exact bit
        · intro j impossible
          cases impossible

theorem noFailureIff (test : Nat → Bool) (N : Nat) :
    firstFalse test N = none ↔ AllPass test N := by
  constructor
  · exact (search test N).1
  · intro ok
    cases hit : firstFalse test N with
    | none => rfl
    | some j =>
      have bad := (search test N).2 j hit
      have clash := (ok j bad.1).symm.trans bad.2.1
      cases clash

/-- Values beyond the given horizon or beyond the local rival count are ignored. -/
structure Reference where
  u : Nat → Nat
  v : Nat → Nat → Nat
  n : Nat → Nat
  err : Nat → Nat

def Allowed (r : Reference) (N : Nat) (a : Nat → Nat) (b : Nat → Nat → Nat) : Prop :=
  ∀ t, Strict t N → Inside (r.u t) (r.err t) (a t) ∧
    ∀ j, Strict j (r.n t) → Inside (r.v t j) (r.err t) (b t j)

def RobustTrace (r : Reference) (N : Nat) : Prop :=
  ∀ a b, Allowed r N a b →
    ∀ t, Strict t N → ∀ j, Strict j (r.n t) → Strict (b t j) (a t)

def worstWinner (r : Reference) (t : Nat) : Nat := lower (r.u t) (r.err t)
def worstRival (r : Reference) (t j : Nat) : Nat := add (r.v t j) (r.err t)

theorem cornerAllowed (r : Reference) (N : Nat) :
    Allowed r N (worstWinner r) (worstRival r) :=
  fun t _ => ⟨(endpoints (r.u t) (r.err t)).1,
    fun j _ => (endpoints (r.v t j) (r.err t)).2⟩

def testAt (r : Reference) (t : Nat) : Bool :=
  check (r.u t) (r.v t) (r.n t) (r.err t)

def firstBad (r : Reference) (N : Nat) : Option Nat := firstFalse (testAt r) N

def firstRival (r : Reference) (t : Nat) : Option Nat :=
  firstFalse (fun j => checkPair (r.u t) (r.v t j) (r.err t)) (r.n t)

/-- Return the earliest failing time and its least failing rival index. -/
def diagnose (r : Reference) (N : Nat) : Option (Nat × Nat) :=
  match firstBad r N with
  | none => none
  | some t =>
    match firstRival r t with
    | none => none
    | some j => some (t, j)

def checkTrace (r : Reference) (N : Nat) : Bool :=
  match firstBad r N with
  | none => true
  | some _ => false

theorem pointwiseIff (r : Reference) (N : Nat) :
    RobustTrace r N ↔ AllPass (testAt r) N := by
  constructor
  · intro win t ht
    cases bit : testAt r t with
    | true => rfl
    | false =>
      have bad := rejectWitness (u := r.u t) (v := r.v t) (n := r.n t) (ε := r.err t) bit
      obtain ⟨j, hj, weak⟩ := bad.2.2
      have strict := win _ _ (cornerAllowed r N) t ht j hj
      exact False.elim (strictIrrefl _ (leTrans strict weak))
  · intro ok a b admissible t ht
    have localBox := admissible t ht
    exact (checkIff (r.u t) (r.v t) (r.n t) (r.err t)).mp (ok t ht)
      (a t) (b t) localBox.1 localBox.2

/-- The exact condition can also be read directly off the reference gaps. -/
theorem traceGapIff (r : Reference) (N : Nat) :
    RobustTrace r N ↔ ∀ t, Strict t N → Gaps (r.u t) (r.v t) (r.n t) (r.err t) := by
  constructor
  · intro win t ht
    exact (scan (r.u t) (r.v t) (r.n t) (r.err t)).1 ((pointwiseIff r N).mp win t ht)
  · intro gaps
    apply (pointwiseIff r N).mpr
    intro t ht
    exact (checkIff (r.u t) (r.v t) (r.n t) (r.err t)).mpr
      ((robustIff _ _ _ _).mpr (gaps t ht))

theorem firstBadIff (r : Reference) (N : Nat) :
    firstBad r N = none ↔ RobustTrace r N :=
  (noFailureIff (testAt r) N).trans (pointwiseIff r N).symm

theorem checkTraceIff (r : Reference) (N : Nat) :
    checkTrace r N = true ↔ RobustTrace r N := by
  have h : checkTrace r N = true ↔ firstBad r N = none := by
    unfold checkTrace
    cases firstBad r N with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun bad => (by cases bad), fun bad => by cases bad⟩
  exact h.trans (firstBadIff r N)

theorem firstRivalIff (r : Reference) (t : Nat) :
    firstRival r t = none ↔ testAt r t = true := by
  let pair := fun j => checkPair (r.u t) (r.v t j) (r.err t)
  constructor
  · intro clear
    apply (checkIff (r.u t) (r.v t) (r.n t) (r.err t)).mpr
    apply (robustIff (r.u t) (r.v t) (r.n t) (r.err t)).mpr
    intro j hj
    exact (aboveSpec _ _).1.mp ((noFailureIff pair (r.n t)).mp clear j hj)
  · intro ok
    apply (noFailureIff pair (r.n t)).mpr
    intro j hj
    exact (aboveSpec (r.u t) (add (r.v t j) (add (r.err t) (r.err t)))).1.mpr
      ((scan (r.u t) (r.v t) (r.n t) (r.err t)).1 ok j hj)

/-- Every earlier time is robust over its full product. At the failing time
all lower rival indices are robust too. One explicit admissible table attains
the violation, including when the winner's lower endpoint clips to zero. -/
theorem rejectTrace {r : Reference} {N : Nat} (bad : checkTrace r N = false) :
    ∃ t j, diagnose r N = some (t, j) ∧ Strict t N ∧ Strict j (r.n t) ∧
      RobustTrace r t ∧
      (∀ i, Strict i j → RobustPair (r.u t) (r.v t i) (r.err t)) ∧
      Allowed r N (worstWinner r) (worstRival r) ∧
      Le (worstWinner r t) (worstRival r t j) := by
  cases hit : firstBad r N with
  | none =>
    unfold checkTrace at bad
    rw [hit] at bad
    cases bad
  | some t =>
    have ht := (search (testAt r) N).2 t hit
    cases rival : firstRival r t with
    | none =>
      have clash := ((firstRivalIff r t).mp rival).symm.trans ht.2.1
      cases clash
    | some j =>
      let pair := fun i => checkPair (r.u t) (r.v t i) (r.err t)
      have hj := (search pair (r.n t)).2 j rival
      have weak := (aboveSpec (r.u t) (add (r.v t j) (add (r.err t) (r.err t)))).2.mp hj.2.1
      have found : diagnose r N = some (t, j) := by
        unfold diagnose
        rw [hit]
        change (match firstRival r t with
          | none => none
          | some i => some (t, i)) = some (t, j)
        rw [rival]
      exact ⟨t, j, found, ht.1, hj.1, (pointwiseIff r t).mpr ht.2.2,
        fun i hi => (checkPairIff _ _ _).mp (hj.2.2 i hi),
        cornerAllowed r N, (badPair weak).2.2⟩

/-- The diagnostic cannot silently miss a rejected time or rival. -/
theorem diagnoseIff (r : Reference) (N : Nat) :
    diagnose r N = none ↔ RobustTrace r N := by
  constructor
  · intro clear
    apply (checkTraceIff r N).mp
    cases bit : checkTrace r N with
    | true => rfl
    | false =>
      obtain ⟨t, j, found, _⟩ := rejectTrace bit
      rw [clear] at found
      cases found
  · intro win
    unfold diagnose
    rw [(firstBadIff r N).mpr win]

/-- info: 'PhotonRecGenTrace.search' does not depend on any axioms -/
#guard_msgs in
#print axioms search

/-- info: 'PhotonRecGenTrace.noFailureIff' does not depend on any axioms -/
#guard_msgs in
#print axioms noFailureIff

/-- info: 'PhotonRecGenTrace.cornerAllowed' does not depend on any axioms -/
#guard_msgs in
#print axioms cornerAllowed

/-- info: 'PhotonRecGenTrace.pointwiseIff' does not depend on any axioms -/
#guard_msgs in
#print axioms pointwiseIff

/-- info: 'PhotonRecGenTrace.traceGapIff' does not depend on any axioms -/
#guard_msgs in
#print axioms traceGapIff

/-- info: 'PhotonRecGenTrace.firstBadIff' does not depend on any axioms -/
#guard_msgs in
#print axioms firstBadIff

/-- info: 'PhotonRecGenTrace.checkTraceIff' does not depend on any axioms -/
#guard_msgs in
#print axioms checkTraceIff

/-- info: 'PhotonRecGenTrace.firstRivalIff' does not depend on any axioms -/
#guard_msgs in
#print axioms firstRivalIff

/-- info: 'PhotonRecGenTrace.rejectTrace' does not depend on any axioms -/
#guard_msgs in
#print axioms rejectTrace

/-- info: 'PhotonRecGenTrace.diagnoseIff' does not depend on any axioms -/
#guard_msgs in
#print axioms diagnoseIff

end PhotonRecGenTrace
