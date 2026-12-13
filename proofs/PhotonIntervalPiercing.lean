import PhotonRecGenPolicy
import PhotonRecGenTrace

/-!
Intervals of successful restoration times, under the same schedule laws.
Each time t with an unsafe never-restored radius contributes one interval
[left m t, t]. Points are the actual restoration decisions of a run.
The left endpoint is computed by finite search, independently of the run.
-/

namespace PhotonIntervalPiercing

open Nat (zero succ)
open PhotonRecGenPeano
open PhotonRecGenMargin (Strict)
open PhotonRecGenRobust (above aboveSpec indexCases)
open PhotonRecGenSchedule
open PhotonRecGenTrace (firstFalse search)

variable {m : Model} {r : Nat}

/-- Radius at t without any restoration. -/
def baseline (m : Model) (r : Nat) : Nat → Nat :=
  Nat.rec r (fun i v => m.update i v)

/-- Radius at t after restoring at s and never again. Earlier values are
padding. Only the restriction to s ≤ t is used. -/
def restored (m : Model) (s : Nat) : Nat → Nat :=
  Nat.rec (m.eta zero) (fun i v =>
    match above s i with
    | true => m.eta (succ i)
    | false => m.update i v)

theorem restoredStart (m : Model) (s : Nat) : restored m s s = m.eta s := by
  cases s with
  | zero => rfl
  | succ i =>
    change (match above (succ i) i with
      | true => m.eta (succ i)
      | false => m.update i (restored m (succ i) i)) = _
    rw [(aboveSpec (succ i) i).1.mpr (leRefl (succ i))]

theorem restoredStep (m : Model) {s t : Nat} (st : Le s t) :
    restored m s (succ t) = m.update t (restored m s t) := by
  change (match above s t with
    | true => m.eta (succ t)
    | false => m.update t (restored m s t)) = _
  rw [(aboveSpec s t).2.mpr st]

/-- Propagate a lower trajectory and an exact trajectory from time s. -/
theorem propagate (laws : Laws m) (a b : Nat → Nat) {s t : Nat}
    (st : Le s t) (initial : Le (a s) (b s))
    (below : ∀ i, Le s i → Le (a (succ i)) (m.update i (a i)))
    (exactStep : ∀ i, Le s i → b (succ i) = m.update i (b i)) :
    Le (a t) (b t) := by
  induction t with
  | zero =>
    cases s with
    | zero => exact initial
    | succ s => exact False.elim st
  | succ t ih =>
    cases indexCases st with
    | inr eq =>
      rw [← eq]
      exact initial
    | inl earlier =>
      have prev : Le s t := earlier
      rw [exactStep t prev]
      exact leTrans (below t prev) (laws.monotone t _ _ (ih prev))

theorem restoredFloor (laws : Laws m) {s t : Nat} (st : Le s t) :
    Le (m.eta t) (restored m s t) := by
  apply propagate laws m.eta (restored m s) st
  · rw [restoredStart]
    exact leRefl _
  · exact fun i _ => laws.floorStep i
  · exact fun _ h => restoredStep m h

/-- Moving the last restoration later cannot enlarge the scoring radius. -/
theorem laterSmaller (laws : Laws m) {s u t : Nat} (su : Le s u) (ut : Le u t) :
    Le (restored m u t) (restored m s t) := by
  apply propagate laws (restored m u) (restored m s) ut
  · rw [restoredStart]
    exact restoredFloor laws su
  · intro i h
    rw [restoredStep m h]
    exact leRefl _
  · exact fun _ h => restoredStep m (leTrans su h)

def Successful (m : Model) (t s : Nat) : Prop :=
  Le s t ∧ m.safe t (restored m s t) = true

theorem successfulLater (laws : Laws m) {s u t : Nat}
    (ok : Successful m t s) (su : Le s u) (ut : Le u t) : Successful m t u :=
  ⟨ut, laws.downward t _ _ (laterSmaller laws su ut) ok.2⟩

theorem successfulNow (laws : Laws m) (t : Nat) : Successful m t t := by
  refine ⟨leRefl t, ?_⟩
  rw [restoredStart]
  exact laws.resetSafe t

/-- Finite search for the first success, including t. Under the laws
the fallback case is impossible. -/
def miss (m : Model) (t s : Nat) : Bool := Bool.not (m.safe t (restored m s t))

def left (m : Model) (t : Nat) : Nat :=
  match firstFalse (miss m t) (succ t) with
  | some s => s
  | none => t

theorem leftLeast (laws : Laws m) (t : Nat) :
    Successful m t (left m t) ∧ ∀ s, Successful m t s → Le (left m t) s := by
  have scan := search (miss m t) (succ t)
  unfold left
  cases hit : firstFalse (miss m t) (succ t) with
  | none =>
    have bad : Bool.not (m.safe t (restored m t t)) = true :=
      scan.1 hit t (leRefl (succ t))
    rw [(successfulNow laws t).2] at bad
    cases bad
  | some i =>
    have found := scan.2 i hit
    have passed : m.safe t (restored m i t) = true := by
      have neg : Bool.not (m.safe t (restored m i t)) = false := found.2.1
      cases bit : m.safe t (restored m i t) with
      | true => rfl
      | false =>
        rw [bit] at neg
        cases neg
    refine ⟨⟨found.1, passed⟩, ?_⟩
    intro s ok
    change Le i s
    cases bt : above i s with
    | false => exact (aboveSpec i s).2.mp bt
    | true =>
      have bad : Bool.not (m.safe t (restored m s t)) = true :=
        found.2.2 s ((aboveSpec i s).1.mp bt)
      rw [ok.2] at bad
      cases bad

theorem successfulIff (laws : Laws m) (t s : Nat) :
    Successful m t s ↔ Le (left m t) s ∧ Le s t :=
  ⟨fun ok => ⟨(leftLeast laws t).2 s ok, ok.1⟩,
    fun h => successfulLater laws (leftLeast laws t).1 h.1 h.2⟩


/-- This is the actual policy output on the arriving state, not an auxiliary
set of reset labels. -/
def bit (m : Model) (p : Policy) (r t : Nat) : Bool :=
  p t (run m p r t).radius

def arrival (m : Model) (p : Policy) (r t : Nat) : Nat :=
  (run m p r t).radius

def used (m : Model) (p : Policy) (r t : Nat) : Nat :=
  chosen m t (arrival m p r t) (bit m p r t)

theorem keep {p : Policy} {t : Nat} (h : bit m p r t = false) :
    used m p r t = arrival m p r t := by
  unfold used
  rw [h]
  rfl

theorem reset {p : Policy} {t : Nat} (h : bit m p r t = true) :
    used m p r t = m.eta t := by
  unfold used
  rw [h]
  rfl

theorem arrivalStep (m : Model) (p : Policy) (r t : Nat) :
    arrival m p r (succ t) = m.update t (used m p r t) := rfl

theorem arrivalSubstep (laws : Laws m) (start : Le (m.eta zero) r)
    (p : Policy) (t : Nat) :
    Le (arrival m p r (succ t)) (m.update t (arrival m p r t)) := by
  rw [arrivalStep]
  apply laws.monotone
  cases h : bit m p r t with
  | false =>
    rw [keep h]
    exact leRefl _
  | true =>
    rw [reset h]
    exact radiusFloor laws p start t

theorem arrivalBelowBaseline (laws : Laws m) (start : Le (m.eta zero) r)
    (p : Policy) (t : Nat) :
    Le (arrival m p r t) (baseline m r t) :=
  propagate laws (arrival m p r) (baseline m r) (s := zero) True.intro
    (leRefl r) (fun i _ => arrivalSubstep laws start p i) (fun _ _ => rfl)

/-- A past restoration s is enough for a bound even if the run restored
again in between. -/
theorem arrivalBelowRestored (laws : Laws m) (start : Le (m.eta zero) r)
    {p : Policy} {s t : Nat} (past : Strict s t) (on : bit m p r s = true) :
    Le (arrival m p r t) (restored m s t) := by
  apply propagate laws (arrival m p r) (restored m s) (s := succ s) past
  · rw [arrivalStep, reset on, restoredStep m (leRefl s), restoredStart]
    exact leRefl _
  · exact fun i _ => arrivalSubstep laws start p i
  · exact fun _ h => restoredStep m (leTrans (leSucc s) h)

/-- Every arrival has either the never-restored radius or the radius
produced by a restoration that actually occurred strictly earlier. -/
theorem arrivalSource (m : Model) (p : Policy) (r t : Nat) :
    arrival m p r t = baseline m r t ∨
    ∃ s, Strict s t ∧ bit m p r s = true ∧ arrival m p r t = restored m s t := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [arrivalStep]
    cases h : bit m p r t with
    | true =>
      refine Or.inr ⟨t, leRefl (succ t), h, ?_⟩
      rw [reset h, restoredStep m (leRefl t), restoredStart]
    | false =>
      rw [keep h]
      cases ih with
      | inl init =>
        rw [init]
        exact Or.inl rfl
      | inr prior =>
        obtain ⟨s, past, on, fromPast⟩ := prior
        refine Or.inr ⟨s, leTrans past (leSucc t), on, ?_⟩
        rw [fromPast, restoredStep m (leTrans (leSucc s) past)]

/-- Only points strictly before the right endpoint count at arrival. -/
def EarlierHit (m : Model) (p : Policy) (r t : Nat) : Prop :=
  ∃ s, Le (left m t) s ∧ Strict s t ∧ bit m p r s = true

theorem arrivalPassIff (laws : Laws m) (start : Le (m.eta zero) r)
    (p : Policy) (t : Nat) :
    m.safe t (arrival m p r t) = true ↔
    m.safe t (baseline m r t) = true ∨ EarlierHit m p r t := by
  constructor
  · intro pass
    cases arrivalSource m p r t with
    | inl same =>
      rw [same] at pass
      exact Or.inl pass
    | inr prior =>
      obtain ⟨s, past, on, fromPast⟩ := prior
      rw [fromPast] at pass
      have ok : Successful m t s := ⟨leTrans (leSucc s) past, pass⟩
      exact Or.inr ⟨s, (leftLeast laws t).2 s ok, past, on⟩
  · intro data
    cases data with
    | inl base =>
      exact laws.downward t _ _ (arrivalBelowBaseline laws start p t) base
    | inr covered =>
      obtain ⟨s, low, past, on⟩ := covered
      have ok := (successfulIff laws t s).mpr ⟨low, leTrans (leSucc s) past⟩
      exact laws.downward t _ _ (arrivalBelowRestored laws start past on) ok.2


/-- Hit each interval whose endpoint would fail without restorations. -/
def Pierces (m : Model) (p : Policy) (r N : Nat) : Prop :=
  ∀ t, Le (succ t) N → m.safe t (baseline m r t) = false →
    ∃ s, Le (left m t) s ∧ Le s t ∧ bit m p r s = true

theorem feasibleIffPierces (laws : Laws m) (start : Le (m.eta zero) r)
    (p : Policy) (N : Nat) : Feasible m p r N ↔ Pierces m p r N := by
  constructor
  · intro feasible t ht fails
    cases on : bit m p r t with
    | true => exact ⟨t, (leftLeast laws t).1.1, leRefl t, on⟩
    | false =>
      have pass : m.safe t (used m p r t) = true := feasible t ht
      rw [keep on] at pass
      cases (arrivalPassIff laws start p t).mp pass with
      | inl good =>
        rw [fails] at good
        cases good
      | inr earlier =>
        obtain ⟨s, low, past, hit⟩ := earlier
        exact ⟨s, low, leTrans (leSucc s) past, hit⟩
  · intro pierces t ht
    change m.safe t (used m p r t) = true
    cases on : bit m p r t with
    | true =>
      rw [reset on]
      exact laws.resetSafe t
    | false =>
      rw [keep on]
      apply (arrivalPassIff laws start p t).mpr
      cases b : m.safe t (baseline m r t) with
      | true => exact Or.inl rfl
      | false =>
        obtain ⟨s, low, st, hit⟩ := pierces t ht b
        cases indexCases st with
        | inl past => exact Or.inr ⟨s, low, past, hit⟩
        | inr eq =>
          rw [eq, on] at hit
          cases hit

/-- Scanning right endpoints in time order, greedy selects t exactly
when t contributes an interval unhit by all earlier selections. -/
theorem greedyRightEndpoint (laws : Laws m) (start : Le (m.eta zero) r)
    (t : Nat) :
    bit m (greedy m) r t = true ↔
    m.safe t (baseline m r t) = false ∧ ¬ EarlierHit m (greedy m) r t := by
  have pass := arrivalPassIff laws start (greedy m) t
  change Bool.not (m.safe t (arrival m (greedy m) r t)) = true ↔ _
  constructor
  · intro on
    have no : m.safe t (baseline m r t) = true ∨ EarlierHit m (greedy m) r t → False := by
      intro h
      rw [pass.mpr h] at on
      cases on
    refine ⟨?_, fun hit => no (Or.inr hit)⟩
    cases b : m.safe t (baseline m r t) with
    | false => rfl
    | true => exact False.elim (no (Or.inl b))
  · intro missed
    cases test : m.safe t (arrival m (greedy m) r t) with
    | false => rfl
    | true =>
      cases pass.mp test with
      | inl base =>
        rw [missed.1] at base
        cases base
      | inr earlier => exact False.elim (missed.2 earlier)

/-- The same intervals characterize full independent-score-box certification. -/
theorem certifiedIffPierces {x : PhotonRecGenPolicy.Problem} {r : Nat}
    (safe : PhotonRecGenPolicy.SafeResets x) (floor : PhotonRecGenPolicy.FloorStep x)
    (start : Le (x.η zero) r) (p : Policy) (N : Nat) :
    PhotonRecGenPolicy.Certified x p r N ↔ Pierces (PhotonRecGenPolicy.model x) p r N :=
  (PhotonRecGenPolicy.feasibleIff x p r N).symm.trans
    (feasibleIffPierces (PhotonRecGenPolicy.scheduleLaws safe floor) start p N)

/-- info: 'PhotonIntervalPiercing.restoredStart' does not depend on any axioms -/
#guard_msgs in
#print axioms restoredStart

/-- info: 'PhotonIntervalPiercing.restoredStep' does not depend on any axioms -/
#guard_msgs in
#print axioms restoredStep

/-- info: 'PhotonIntervalPiercing.propagate' does not depend on any axioms -/
#guard_msgs in
#print axioms propagate

/-- info: 'PhotonIntervalPiercing.restoredFloor' does not depend on any axioms -/
#guard_msgs in
#print axioms restoredFloor

/-- info: 'PhotonIntervalPiercing.laterSmaller' does not depend on any axioms -/
#guard_msgs in
#print axioms laterSmaller

/-- info: 'PhotonIntervalPiercing.successfulLater' does not depend on any axioms -/
#guard_msgs in
#print axioms successfulLater

/-- info: 'PhotonIntervalPiercing.successfulNow' does not depend on any axioms -/
#guard_msgs in
#print axioms successfulNow

/-- info: 'PhotonIntervalPiercing.leftLeast' does not depend on any axioms -/
#guard_msgs in
#print axioms leftLeast

/-- info: 'PhotonIntervalPiercing.successfulIff' does not depend on any axioms -/
#guard_msgs in
#print axioms successfulIff

/-- info: 'PhotonIntervalPiercing.keep' does not depend on any axioms -/
#guard_msgs in
#print axioms keep

/-- info: 'PhotonIntervalPiercing.reset' does not depend on any axioms -/
#guard_msgs in
#print axioms reset

/-- info: 'PhotonIntervalPiercing.arrivalStep' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalStep

/-- info: 'PhotonIntervalPiercing.arrivalSubstep' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalSubstep

/-- info: 'PhotonIntervalPiercing.arrivalBelowBaseline' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalBelowBaseline

/-- info: 'PhotonIntervalPiercing.arrivalBelowRestored' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalBelowRestored

/-- info: 'PhotonIntervalPiercing.arrivalSource' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalSource

/-- info: 'PhotonIntervalPiercing.arrivalPassIff' does not depend on any axioms -/
#guard_msgs in
#print axioms arrivalPassIff

/-- info: 'PhotonIntervalPiercing.feasibleIffPierces' does not depend on any axioms -/
#guard_msgs in
#print axioms feasibleIffPierces

/-- info: 'PhotonIntervalPiercing.greedyRightEndpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms greedyRightEndpoint

/-- info: 'PhotonIntervalPiercing.certifiedIffPierces' does not depend on any axioms -/
#guard_msgs in
#print axioms certifiedIffPierces

end PhotonIntervalPiercing
