/-!
Finite subcovers on a closed interval in a dense linearly ordered space.
No point equality or choice operation is required. A total preorder with
a compatible strict comparison suffices.

The main theorem uses the positive formulation of supremum: every point
strictly below the supremum lies strictly below a member of the set.
The ordinary least-upper-bound property is proved below. In the other direction
the bridge from an ordinary least upper bound explicitly takes excluded
middle as an argument. The positive-supremum proof does not use that bridge.

A finite list of cover indices may contain repetitions. This statement
concerns open neighborhoods of a continuous parameter, independently
of any integer scheduling rule or minimum-cardinality problem.
-/

namespace OrderIntervalCover

universe u v w
variable {A : Type u} {I : Type v} {Y : Type w}

structure OrderData (A : Type u) where
  le : A → A → Prop
  lt : A → A → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  weaken : ∀ {x y}, lt x y → le x y
  irrefl : ∀ x, lt x x → False
  leLt : ∀ {x y z}, le x y → lt y z → lt x z
  ltLe : ∀ {x y z}, lt x y → le y z → lt x z
  split : ∀ x y, le x y ∨ lt y x
  dense : ∀ {x y}, lt x y → ∃ z, lt x z ∧ lt z y

def Upper (o : OrderData A) (S : A → Prop) (c : A) : Prop :=
  ∀ x, S x → o.le x c

def IsSup (o : OrderData A) (S : A → Prop) (c : A) : Prop :=
  Upper o S c ∧ ∀ l, o.lt l c → ∃ x, S x ∧ o.lt l x

def Complete (o : OrderData A) : Prop :=
  ∀ S : A → Prop, (∃ x, S x) → (∃ z, Upper o S z) → ∃ c, IsSup o S c

def LeastUpperBounds (o : OrderData A) : Prop :=
  ∀ S : A → Prop, (∃ x, S x) → (∃ z, Upper o S z) →
    ∃ c, Upper o S c ∧ ∀ z, Upper o S z → o.le c z

theorem supLeast {o : OrderData A} {S : A → Prop} {c z : A}
    (h : IsSup o S c) (uz : Upper o S z) : o.le c z := by
  cases o.split c z with
  | inl yes => exact yes
  | inr lt =>
    obtain ⟨x, hx, zx⟩ := h.2 z lt
    exact False.elim (o.irrefl z (o.ltLe zx (uz x hx)))

theorem leastUpperBoundsOfComplete {o : OrderData A} (h : Complete o) :
    LeastUpperBounds o := by
  intro S nonempty bounded
  obtain ⟨c, hc⟩ := h S nonempty bounded
  exact ⟨c, hc.1, fun _ uz => supLeast hc uz⟩

/-- Classical conversion only. The logical principle is a parameter. -/
theorem completeOfLeastUpperBounds {o : OrderData A}
    (lub : LeastUpperBounds o) (em : ∀ P : Prop, P ∨ ¬ P) : Complete o := by
  intro S nonempty bounded
  obtain ⟨c, upper, least⟩ := lub S nonempty bounded
  refine ⟨c, upper, ?_⟩
  intro l lc
  cases em (∃ x, S x ∧ o.lt l x) with
  | inl witness => exact witness
  | inr none =>
    have ul : Upper o S l := by
      intro x hx
      cases o.split x l with
      | inl yes => exact yes
      | inr no => exact False.elim (none ⟨x, hx, no⟩)
    exact False.elim (o.irrefl l (o.ltLe lc (least l ul)))

def Closed (o : OrderData A) (a b x : A) : Prop := o.le a x ∧ o.le x b

def Around (o : OrderData A) (l r x : A) : Prop := o.lt l x ∧ o.lt x r

/-- Each parameter has strict left and right bounds, and one cover element
contains all points of the neighborhood that belong to the target interval. -/
def NeighborhoodCover (o : OrderData A) (a b : A) (U : I → A → Prop) : Prop :=
  ∀ x, Closed o a b x →
    ∃ i l r, Around o l r x ∧ ∀ y, Closed o a b y → Around o l r y → U i y

def FiniteSubcover (o : OrderData A) (a b : A) (U : I → A → Prop) : Prop :=
  ∃ indices : List I, ∀ y, Closed o a b y →
    ∃ i, List.Mem i indices ∧ U i y

/-- The set of right endpoints admitting some finite list for the prefix. -/
def Reached (o : OrderData A) (a b : A) (U : I → A → Prop) (x : A) : Prop :=
  Closed o a b x ∧ FiniteSubcover o a x U

theorem reachedStart {o : OrderData A} {a b : A} {U : I → A → Prop}
    (ab : o.le a b) (cover : NeighborhoodCover o a b U) :
    Reached o a b U a := by
  obtain ⟨i, l, r, near, member⟩ := cover a ⟨o.refl a, ab⟩
  refine ⟨⟨o.refl a, ab⟩, [i], ?_⟩
  intro y hy
  exact ⟨i, List.Mem.head [], member y ⟨hy.1, o.trans hy.2 ab⟩
    ⟨o.ltLe near.1 hy.1, o.leLt hy.2 near.2⟩⟩

/-- One more index connects an already covered prefix to any right endpoint
of the target lying strictly before r, provided the old prefix reaches past l. -/
theorem extendPrefix {o : OrderData A} {a b x z l r : A} {U : I → A → Prop}
    (old : Reached o a b U x) (goal : Closed o a b z)
    (lx : o.lt l x) (zr : o.lt z r) (i : I)
    (member : ∀ y, Closed o a b y → Around o l r y → U i y) :
    Reached o a b U z := by
  obtain ⟨indices, earlier⟩ := old.2
  refine ⟨goal, i :: indices, ?_⟩
  intro y hy
  cases o.split y x with
  | inl yx =>
    obtain ⟨j, hj, inside⟩ := earlier y ⟨hy.1, yx⟩
    exact ⟨j, List.Mem.tail i hj, inside⟩
  | inr xy =>
    exact ⟨i, List.Mem.head indices, member y ⟨hy.1, o.trans hy.2 goal.2⟩
      ⟨o.ltLe lx (o.weaken xy), o.leLt hy.2 zr⟩⟩

/-- A supremum of reached endpoints is enough. No choice of an endpoint
for each prefix is needed. -/
theorem finiteSubcoverOfSup {o : OrderData A} {a b c : A} {U : I → A → Prop}
    (ab : o.le a b) (cover : NeighborhoodCover o a b U)
    (sup : IsSup o (Reached o a b U) c) : FiniteSubcover o a b U := by
  have ac := sup.1 a (reachedStart ab cover)
  have cb : o.le c b := supLeast sup (fun _ reached => reached.1.2)
  obtain ⟨i, l, r, near, member⟩ := cover c ⟨ac, cb⟩
  obtain ⟨x, old, lx⟩ := sup.2 l near.1
  obtain ⟨d, cd, dr⟩ := o.dense near.2
  cases o.split b d with
  | inl bd =>
    exact (extendPrefix old ⟨ab, o.refl b⟩ lx (o.leLt bd dr) i member).2
  | inr db =>
    have beyond : Closed o a b d := ⟨o.trans ac (o.weaken cd), o.weaken db⟩
    have impossible := sup.1 d (extendPrefix old beyond lx dr i member)
    exact False.elim (o.irrefl c (o.ltLe cd impossible))

theorem finiteSubcover (o : OrderData A) (complete : Complete o)
    {a b : A} (ab : o.le a b) (U : I → A → Prop)
    (cover : NeighborhoodCover o a b U) : FiniteSubcover o a b U := by
  obtain ⟨c, sup⟩ := complete (Reached o a b U)
    ⟨a, reachedStart ab cover⟩ ⟨b, fun _ h => h.1.2⟩
  exact finiteSubcoverOfSup ab cover sup

theorem finiteSubcoverOfLeastUpperBounds (o : OrderData A) (lub : LeastUpperBounds o)
    (em : ∀ P : Prop, P ∨ ¬ P) {a b : A} (ab : o.le a b) (U : I → A → Prop)
    (cover : NeighborhoodCover o a b U) : FiniteSubcover o a b U :=
  finiteSubcover o (completeOfLeastUpperBounds lub em) ab U cover


/-- Only the inverse-image neighborhood property is needed of the curve.
The family of open sets may be supplied by any target topology. -/
def ContinuousOn (o : OrderData A) (a b : A) (isOpen : (Y → Prop) → Prop)
    (γ : A → Y) : Prop :=
  ∀ x, Closed o a b x → ∀ V, isOpen V → V (γ x) →
    ∃ l r, Around o l r x ∧ ∀ y, Closed o a b y → Around o l r y → V (γ y)

def Pullback (γ : A → Y) (V : I → Y → Prop) (i : I) (t : A) : Prop := V i (γ t)

theorem pullbackCover {o : OrderData A} {a b : A} {isOpen : (Y → Prop) → Prop}
    {γ : A → Y} {V : I → Y → Prop}
    (continuous : ContinuousOn o a b isOpen γ) (opens : ∀ i, isOpen (V i))
    (covers : ∀ x, Closed o a b x → ∃ i, V i (γ x)) :
    NeighborhoodCover o a b (Pullback γ V) := by
  intro x hx
  obtain ⟨i, member⟩ := covers x hx
  obtain ⟨l, r, near, inside⟩ := continuous x hx (V i) (opens i) member
  exact ⟨i, l, r, near, inside⟩

/-- One finite list of original indices covers every value on the curve.
The conclusion ranges over parameters, so no surjectivity or point equality
is required in the codomain. -/
theorem curveFiniteSubcover (o : OrderData A) (complete : Complete o)
    {a b : A} (ab : o.le a b) {isOpen : (Y → Prop) → Prop}
    {γ : A → Y} (continuous : ContinuousOn o a b isOpen γ)
    (V : I → Y → Prop) (opens : ∀ i, isOpen (V i))
    (covers : ∀ x, Closed o a b x → ∃ i, V i (γ x)) :
    ∃ indices : List I, ∀ t, Closed o a b t →
      ∃ i, List.Mem i indices ∧ V i (γ t) :=
  finiteSubcover o complete ab (Pullback γ V) (pullbackCover continuous opens covers)

/-- info: 'OrderIntervalCover.supLeast' does not depend on any axioms -/
#guard_msgs in
#print axioms supLeast

/-- info: 'OrderIntervalCover.leastUpperBoundsOfComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms leastUpperBoundsOfComplete

/-- info: 'OrderIntervalCover.completeOfLeastUpperBounds' does not depend on any axioms -/
#guard_msgs in
#print axioms completeOfLeastUpperBounds

/-- info: 'OrderIntervalCover.reachedStart' does not depend on any axioms -/
#guard_msgs in
#print axioms reachedStart

/-- info: 'OrderIntervalCover.extendPrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms extendPrefix

/-- info: 'OrderIntervalCover.finiteSubcoverOfSup' does not depend on any axioms -/
#guard_msgs in
#print axioms finiteSubcoverOfSup

/-- info: 'OrderIntervalCover.finiteSubcover' does not depend on any axioms -/
#guard_msgs in
#print axioms finiteSubcover

/-- info: 'OrderIntervalCover.finiteSubcoverOfLeastUpperBounds' does not depend on any axioms -/
#guard_msgs in
#print axioms finiteSubcoverOfLeastUpperBounds

/-- info: 'OrderIntervalCover.pullbackCover' does not depend on any axioms -/
#guard_msgs in
#print axioms pullbackCover

/-- info: 'OrderIntervalCover.curveFiniteSubcover' does not depend on any axioms -/
#guard_msgs in
#print axioms curveFiniteSubcover

end OrderIntervalCover
