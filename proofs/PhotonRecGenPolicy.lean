import PhotonRecGenSchedule
import PhotonRecGenRobust

/-!
Minimum unit-cost resets for strict robustness on score boxes.

The same data apply to all policies. At time t there is one distinguished
candidate and n t rivals. The radius used for the comparison is the radius
after the optional reset and before the next update. A rejection supplies
an admissible box point, which need not be reachable by a trained model.
-/

namespace PhotonRecGenPolicy
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonRecGenMargin (Strict)
open PhotonRecGenSchedule
open PhotonRecGenRobust

structure Problem where
  u : Nat → Nat
  v : Nat → Nat → Nat
  n : Nat → Nat
  g : Nat → Nat
  L : Nat → Nat
  δ : Nat → Nat
  η : Nat → Nat

def model (x : Problem) : Model where
  eta := x.η
  safe := fun t r => check (x.u t) (x.v t) (x.n t) (mul r (x.g t))
  update := fun t r => add (mul r (x.L t)) (x.δ t)

/-- Executable policy. Reset exactly when the score scan fails. -/
def policy (x : Problem) : Policy := greedy (model x)

def radius (x : Problem) (p : Policy) (r₀ t : Nat) : Nat :=
  let r := (run (model x) p r₀ t).radius
  chosen (model x) t r (p t r)

def BoxAt (x : Problem) (t r : Nat) : Prop :=
  Robust (x.u t) (x.v t) (x.n t) (mul r (x.g t))

def Certified (x : Problem) (p : Policy) (r₀ T : Nat) : Prop :=
  ∀ t, Strict t T → BoxAt x t (radius x p r₀ t)

def SafeResets (x : Problem) : Prop := ∀ t, BoxAt x t (x.η t)

def FloorStep (x : Problem) : Prop :=
  ∀ t, Le (x.η (succ t)) (add (mul (x.η t) (x.L t)) (x.δ t))

theorem safeIff (x : Problem) (t r : Nat) :
    (model x).safe t r = true ↔ BoxAt x t r :=
  checkIff (x.u t) (x.v t) (x.n t) (mul r (x.g t))

theorem insideMono {a b u z : Nat} (ab : Le a b) (inside : Inside u a z) :
    Inside u b z :=
  ⟨leTrans inside.1 (addMono (leRefl z) ab), leTrans inside.2 (addMono (leRefl u) ab)⟩

theorem downward (x : Problem) (t a b : Nat) (ab : Le a b)
    (pass : (model x).safe t b = true) : (model x).safe t a = true := by
  have bound := mulMono (x.g t) ab
  have win := (safeIff x t b).mp pass
  apply (safeIff x t a).mpr
  intro y z hy hz
  exact win y z (insideMono bound hy) (fun j hj => insideMono bound (hz j hj))

theorem monotone (x : Problem) (t a b : Nat) (ab : Le a b) :
    Le ((model x).update t a) ((model x).update t b) :=
  addRight (mulMono (x.L t) ab) (x.δ t)

theorem scheduleLaws {x : Problem} (safe : SafeResets x) (floor : FloorStep x) :
    Laws (model x) :=
  ⟨downward x, fun t => (safeIff x t _).mpr (safe t), monotone x, floor⟩

theorem feasibleIff (x : Problem) (p : Policy) (r₀ T : Nat) :
    Feasible (model x) p r₀ T ↔ Certified x p r₀ T :=
  ⟨fun ok t ht => (safeIff x t _).mp (ok t ht),
   fun win t ht => (safeIff x t _).mpr (win t ht)⟩

/-- All decisions are robust. Against any policy robust through T, each
prefix costs no more resets. At equal cost the next radius is no larger. -/
theorem robustOptimal {x : Problem} {r₀ : Nat}
    (safe : SafeResets x) (floor : FloorStep x) (start : Le (x.η zero) r₀) (T : Nat) :
    Certified x (policy x) r₀ T ∧
    ∀ p, Certified x p r₀ T → ∀ t, Le t T →
      Dominates (run (model x) (policy x) r₀ t) (run (model x) p r₀ t) := by
  have opt := greedyOptimal (scheduleLaws safe floor) start T
  exact ⟨(feasibleIff x _ r₀ T).mp opt.1,
    fun p hp => opt.2 p ((feasibleIff x p r₀ T).mpr hp)⟩

/-- Search the finite prefix constructively for a failed check. -/
theorem prefixCases (x : Problem) (p : Policy) (r₀ T : Nat) :
    Certified x p r₀ T ∨
    ∃ t, Strict t T ∧ (model x).safe t (radius x p r₀ t) = false := by
  induction T with
  | zero => exact Or.inl (fun _ ht => False.elim ht)
  | succ k ih =>
    cases ih with
    | inr fail =>
      obtain ⟨t, ht, bad⟩ := fail
      exact Or.inr ⟨t, leTrans ht (leSucc k), bad⟩
    | inl earlier =>
      cases bit : (model x).safe k (radius x p r₀ k) with
      | false => exact Or.inr ⟨k, leRefl (succ k), bit⟩
      | true =>
        apply Or.inl
        intro t ht
        cases indexCases (j := t) (n := k) ht with
        | inl prev => exact earlier t prev
        | inr last =>
          rw [last]
          exact (safeIff x k _).mp bit

/-- Lower the winner and raise every rival. This single table is inside
the box and some rival ties or exceeds the distinguished score. -/
def AdverseTable (x : Problem) (t r : Nat) : Prop :=
  let ε := mul r (x.g t)
  Inside (x.u t) ε (lower (x.u t) ε) ∧
  (∀ j, Strict j (x.n t) → Inside (x.v t j) ε (add (x.v t j) ε)) ∧
  ∃ j, Strict j (x.n t) ∧ Le (lower (x.u t) ε) (add (x.v t j) ε)

/-- A cheaper schedule has a time and an explicit admissible counterexample
in the full score box. No assumption on that schedule's safety is needed. -/
theorem cheaperWitness {x : Problem} {r₀ T : Nat}
    (safe : SafeResets x) (floor : FloorStep x) (start : Le (x.η zero) r₀)
    (p : Policy)
    (less : Strict (run (model x) p r₀ T).count (run (model x) (policy x) r₀ T).count) :
    ∃ t, Strict t T ∧ AdverseTable x t (radius x p r₀ t) := by
  cases prefixCases x p r₀ T with
  | inl ok =>
    have bound := ((robustOptimal safe floor start T).2 p ok T (leRefl T)).1
    exact False.elim (noSuccessor _ (leTrans less bound))
  | inr fail =>
    obtain ⟨t, ht, bad⟩ := fail
    exact ⟨t, ht, rejectWitness bad⟩

def one : Nat := succ zero
def two : Nat := succ one
def three : Nat := succ two

/-- Rival zero and scores 7, 5, 1, 1, ... give safe thresholds 3, 2, 0, 0, ...
The update is the identity and the reset radii are 0, 2, 0, 0, ... -/
def exampleData : Problem where
  u := fun t => match t with
    | zero => succ (add three three)
    | succ zero => succ (add two two)
    | succ (succ _) => one
  v := fun _ _ => zero
  n := fun _ => one
  g := fun _ => one
  L := fun _ => one
  δ := fun _ => zero
  η := fun t => match t with
    | zero => zero
    | succ zero => two
    | succ (succ _) => zero

def early : Policy := fun t _ => match t with
  | zero => true
  | succ _ => false

theorem identityUpdate (t r : Nat) : (model exampleData).update t r = r :=
  Nat.rec (motive := fun k => mul k one = k)
    rfl (fun _ ih => congrArg succ ih) r

theorem threeChecks (p : Policy)
    (a : (model exampleData).safe zero (radius exampleData p three zero) = true)
    (b : (model exampleData).safe one (radius exampleData p three one) = true)
    (c : (model exampleData).safe two (radius exampleData p three two) = true) :
    Certified exampleData p three three := by
  apply (feasibleIff _ _ _ _).mp
  intro t ht
  cases t with
  | zero => exact a
  | succ t =>
    cases t with
    | zero => exact b
    | succ t =>
      cases t with
      | zero => exact c
      | succ _ => exact False.elim ht

/-- Dropping the floor hypothesis alone can break optimality. The greedy
schedule resets at times 1 and 2. A single reset at time 0 suffices. -/
theorem floorCounterexample :
    SafeResets exampleData ∧ Le (exampleData.η zero) three ∧
    ¬ FloorStep exampleData ∧
    Certified exampleData (policy exampleData) three three ∧
    Certified exampleData early three three ∧
    (run (model exampleData) (policy exampleData) three three).count = two ∧
    (run (model exampleData) early three three).count = one ∧
    Strict (run (model exampleData) early three three).count
      (run (model exampleData) (policy exampleData) three three).count := by
  refine ⟨?_, True.intro, fun floor => False.elim (floor zero),
    threeChecks _ rfl rfl rfl, threeChecks _ rfl rfl rfl, rfl, rfl, True.intro⟩
  intro t
  apply (safeIff _ _ _).mp
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ _ => rfl


/-- info: 'PhotonRecGenPolicy.safeIff' does not depend on any axioms -/
#guard_msgs in
#print axioms safeIff

/-- info: 'PhotonRecGenPolicy.insideMono' does not depend on any axioms -/
#guard_msgs in
#print axioms insideMono

/-- info: 'PhotonRecGenPolicy.downward' does not depend on any axioms -/
#guard_msgs in
#print axioms downward

/-- info: 'PhotonRecGenPolicy.monotone' does not depend on any axioms -/
#guard_msgs in
#print axioms monotone

/-- info: 'PhotonRecGenPolicy.scheduleLaws' does not depend on any axioms -/
#guard_msgs in
#print axioms scheduleLaws

/-- info: 'PhotonRecGenPolicy.feasibleIff' does not depend on any axioms -/
#guard_msgs in
#print axioms feasibleIff

/-- info: 'PhotonRecGenPolicy.robustOptimal' does not depend on any axioms -/
#guard_msgs in
#print axioms robustOptimal

/-- info: 'PhotonRecGenPolicy.prefixCases' does not depend on any axioms -/
#guard_msgs in
#print axioms prefixCases

/-- info: 'PhotonRecGenPolicy.cheaperWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms cheaperWitness

/-- info: 'PhotonRecGenPolicy.identityUpdate' does not depend on any axioms -/
#guard_msgs in
#print axioms identityUpdate

/-- info: 'PhotonRecGenPolicy.threeChecks' does not depend on any axioms -/
#guard_msgs in
#print axioms threeChecks

/-- info: 'PhotonRecGenPolicy.floorCounterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms floorCounterexample

end PhotonRecGenPolicy
