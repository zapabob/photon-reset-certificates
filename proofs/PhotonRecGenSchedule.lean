import PhotonRecGenPeano

/-!
A reset costs one unit and is available before each decision. A run of
length n contains decisions at times 0 through n-1. Its final radius is
the input to the next decision, before any reset at time n. Neither the
test nor the update needs to be constant in time.

The result concerns certificates for a common sequence of tests and
updates. It does not optimize elapsed time or assert that a rejected
radius would actually change a token.
-/

namespace PhotonRecGenSchedule
open Nat (zero succ)
open PhotonRecGenPeano

structure Model where
  eta : Nat → Nat
  safe : Nat → Nat → Bool
  update : Nat → Nat → Nat

/-- The reset radius is safe and remains a lower bound after one step.
A tighter radius passes any test already passed by a looser one. -/
structure Laws (m : Model) : Prop where
  downward : ∀ t a b, Le a b → m.safe t b = true → m.safe t a = true
  resetSafe : ∀ t, m.safe t (m.eta t) = true
  monotone : ∀ t a b, Le a b → Le (m.update t a) (m.update t b)
  floorStep : ∀ t, Le (m.eta (succ t)) (m.update t (m.eta t))

/-- True requests a reset. Every prescribed Boolean schedule s can be
represented by the policy (fun t _ => s t), even if chosen offline. -/
abbrev Policy := Nat → Nat → Bool

def greedy (m : Model) : Policy := fun t r => !(m.safe t r)

structure State where
  count : Nat
  radius : Nat

def chosen (m : Model) (t r : Nat) (reset : Bool) : Nat :=
  match reset with
  | false => r
  | true => m.eta t

def advance (m : Model) (t : Nat) (x : State) (reset : Bool) : State :=
  ⟨match reset with
    | false => x.count
    | true => succ x.count,
   m.update t (chosen m t x.radius reset)⟩

def run (m : Model) (p : Policy) (r₀ n : Nat) : State :=
  Nat.rec (motive := fun _ => State) ⟨zero, r₀⟩
    (fun t x => advance m t x (p t x.radius)) n

/-- Every decision in the indicated prefix passes after its optional reset. -/
def Feasible (m : Model) (p : Policy) (r₀ n : Nat) : Prop :=
  ∀ t, Le (succ t) n →
    let r := (run m p r₀ t).radius
    m.safe t (chosen m t r (p t r)) = true

/-- Fewer resets take priority. Equal counts require no larger radius. -/
def Dominates (x y : State) : Prop :=
  Le x.count y.count ∧ (x.count = y.count → Le x.radius y.radius)

theorem noSuccessor (n : Nat) : Le (succ n) n → False :=
  Nat.rec (motive := fun k => Le (succ k) k → False)
    (fun h => h) (fun _ ih h => ih h) n

theorem strictOfNe {a b : Nat} (h : Le a b) (ne : a ≠ b) : Le (succ a) b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (ne rfl)
    | succ b => exact True.intro
  | succ a ih =>
    cases b with
    | zero => exact False.elim h
    | succ b => exact ih (b := b) h (fun eq => ne (congrArg succ eq))

variable {m : Model}

theorem greedyFeasible (laws : Laws m) (r₀ n : Nat) : Feasible m (greedy m) r₀ n := by
  intro t _
  have pass (r : Nat) : m.safe t (chosen m t r (greedy m t r)) = true := by
    unfold greedy
    cases h : m.safe t r with
    | false => exact laws.resetSafe t
    | true => exact h
  exact pass _

/-- Even a policy that fails a test cannot undershoot the reset floor. -/
theorem radiusFloor (laws : Laws m) (p : Policy) {r₀ : Nat}
    (start : Le (m.eta zero) r₀) (n : Nat) :
    Le (m.eta n) (run m p r₀ n).radius := by
  induction n with
  | zero => exact start
  | succ t ih =>
    let r := (run m p r₀ t).radius
    have lower : Le (m.eta t) (chosen m t r (p t r)) := by
      cases p t r with
      | false => exact ih
      | true => exact leRefl _
    exact leTrans (laws.floorStep t) (laws.monotone t _ _ lower)

/-- If only greedy resets, equal prior counts would make its old radius
safe by downward closure. Thus the other policy had already paid for
at least one more reset. The reset floor then restores the radius order. -/
theorem stepDominance (laws : Laws m) (t : Nat) (g a : State) (reset : Bool)
    (before : Dominates g a)
    (lower : Le (m.eta t) a.radius)
    (pass : m.safe t (chosen m t a.radius reset) = true) :
    Dominates (advance m t g (greedy m t g.radius)) (advance m t a reset) := by
  unfold greedy
  cases hs : m.safe t g.radius with
  | true =>
    cases reset with
    | false => exact ⟨before.1, fun eq => laws.monotone t _ _ (before.2 eq)⟩
    | true =>
      have ne : g.count ≠ succ a.count := by
        intro eq
        have h := before.1
        rw [eq] at h
        exact noSuccessor a.count h
      exact ⟨leTrans before.1 (leSucc a.count), fun eq => False.elim (ne eq)⟩
  | false =>
    cases reset with
    | true => exact ⟨before.1, fun _ => leRefl _⟩
    | false =>
      have ne : g.count ≠ a.count := by
        intro eq
        have yes := laws.downward t _ _ (before.2 eq) pass
        rw [hs] at yes
        exact Bool.noConfusion yes
      exact ⟨strictOfNe before.1 ne, fun _ => laws.monotone t _ _ lower⟩

/-- Only feasibility up to n is needed to compare states after n steps. -/
theorem prefixDominance (laws : Laws m) {r₀ : Nat} (start : Le (m.eta zero) r₀)
    (p : Policy) (n : Nat) (feasible : Feasible m p r₀ n) :
    Dominates (run m (greedy m) r₀ n) (run m p r₀ n) := by
  induction n with
  | zero => exact ⟨leRefl zero, fun _ => leRefl r₀⟩
  | succ t ih =>
    have prev := ih (fun i hi => feasible i (leTrans hi (leSucc t)))
    exact stepDominance laws t _ _ _ prev (radiusFloor laws p start t)
      (feasible t (leRefl (succ t)))

/-- The greedy run passes every test. Simultaneously at each prefix its
reset count is minimal, and among equal counts its next radius is minimal. -/
theorem greedyOptimal (laws : Laws m) {r₀ : Nat}
    (start : Le (m.eta zero) r₀) (n : Nat) :
    Feasible m (greedy m) r₀ n ∧
    ∀ p, Feasible m p r₀ n → ∀ t, Le t n →
      Dominates (run m (greedy m) r₀ t) (run m p r₀ t) := by
  refine ⟨greedyFeasible laws r₀ n, ?_⟩
  intro p feasible t ht
  exact prefixDominance laws start p t (fun i hi => feasible i (leTrans hi ht))

theorem minimumResets (laws : Laws m) {r₀ : Nat}
    (start : Le (m.eta zero) r₀) (n : Nat) (p : Policy) (feasible : Feasible m p r₀ n) :
    Le (run m (greedy m) r₀ n).count (run m p r₀ n).count :=
  (prefixDominance laws start p n feasible).1

/-- info: 'PhotonRecGenSchedule.noSuccessor' does not depend on any axioms -/
#guard_msgs in
#print axioms noSuccessor

/-- info: 'PhotonRecGenSchedule.strictOfNe' does not depend on any axioms -/
#guard_msgs in
#print axioms strictOfNe

/-- info: 'PhotonRecGenSchedule.greedyFeasible' does not depend on any axioms -/
#guard_msgs in
#print axioms greedyFeasible

/-- info: 'PhotonRecGenSchedule.radiusFloor' does not depend on any axioms -/
#guard_msgs in
#print axioms radiusFloor

/-- info: 'PhotonRecGenSchedule.stepDominance' does not depend on any axioms -/
#guard_msgs in
#print axioms stepDominance

/-- info: 'PhotonRecGenSchedule.prefixDominance' does not depend on any axioms -/
#guard_msgs in
#print axioms prefixDominance

/-- info: 'PhotonRecGenSchedule.greedyOptimal' does not depend on any axioms -/
#guard_msgs in
#print axioms greedyOptimal

/-- info: 'PhotonRecGenSchedule.minimumResets' does not depend on any axioms -/
#guard_msgs in
#print axioms minimumResets

end PhotonRecGenSchedule
