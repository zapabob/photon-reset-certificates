/- Prefix-reachable last resets. Row k+1 is decision k, and code k+1
   pays for a reset at that decision. Code 0 is the free initial state.
   No assumption about the raw row below the preceding minimum is needed. -/
namespace ReachScan

def K (A : Nat → Nat → Bool) : Nat → Nat → Prop
  | 0, i => i = 0
  | k + 1, i => (K A k i ∨ i = k + 1) ∧ A (k + 1) i = true

def Safe (A : Nat → Nat → Bool) : Prop := ∀ k, A (k + 1) (k + 1) = true

def Suffix (P : Nat → Prop) (m h : Nat) : Prop :=
  m ≤ h ∧ ∀ i, P i ↔ m ≤ i ∧ i ≤ h

def NoHoles (row : Nat → Bool) (j h : Nat) : Prop :=
  ∀ i, j ≤ i → i ≤ h → row i = true

/-- Scan at most fuel+1 positions. Return (index, queries), counting the final
    probe. The index is one past the window if all probes fail. -/
def scan (row : Nat → Bool) (lo : Nat) : Nat → Nat × Nat
  | 0 => match row lo with
    | true => (lo, 1)
    | false => (lo + 1, 1)
  | n + 1 => match row lo with
    | true => (lo, 1)
    | false =>
      let p := scan row (lo + 1) n
      (p.1, p.2 + 1)

def step (row : Nat → Bool) (lo hi : Nat) : Nat × Nat := scan row lo (hi - lo)

def walk (A : Nat → Nat → Bool) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let p := walk A k
    let q := step (A (k + 1)) p.1 (k + 1)
    (q.1, p.2 + q.2)

theorem scanSpec (row : Nat → Bool) (lo fuel : Nat)
    (safe : row (lo + fuel) = true) :
    let p := scan row lo fuel
    lo ≤ p.1 ∧ p.1 ≤ lo + fuel ∧ row p.1 = true ∧
    (∀ i, lo ≤ i → i < p.1 → row i = false) ∧ lo + p.2 = p.1 + 1 := by
  induction fuel generalizing lo with
  | zero =>
    change row lo = true at safe
    dsimp only
    rw [scan, safe]
    exact ⟨Nat.le_refl _, Nat.le_refl _, safe,
      fun _ h lt => False.elim (Nat.not_lt_of_ge h lt), rfl⟩
  | succ n ih =>
    dsimp only
    rw [scan]
    cases e : row lo with
    | true =>
      exact ⟨Nat.le_refl _, Nat.le_add_right _ _, e,
        fun _ h lt => False.elim (Nat.not_lt_of_ge h lt), rfl⟩
    | false =>
      have eq : lo + 1 + n = lo + (n + 1) := Nat.succ_add lo n
      have ok : row (lo + 1 + n) = true := by rw [eq]; exact safe
      obtain ⟨low, high, pass, failed, queries⟩ := ih (lo + 1) ok
      refine ⟨Nat.le_trans (Nat.le_succ lo) low, Nat.le_trans high (Nat.le_of_eq eq),
        pass, ?_, ?_⟩
      · intro i li lt
        cases Nat.eq_or_lt_of_le li with
        | inl same => exact same ▸ e
        | inr gt => exact failed i gt lt
      · exact (Nat.succ_add lo _).symm.trans queries

theorem candidates (A : Nat → Nat → Bool) (k m : Nat)
    (prev : Suffix (K A k) m k) (i : Nat) :
    K A (k + 1) i ↔ (m ≤ i ∧ i ≤ k + 1) ∧ A (k + 1) i = true := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    cases h.1 with
    | inl old =>
      obtain ⟨lo, hi⟩ := (prev.2 i).mp old
      exact ⟨lo, Nat.le_succ_of_le hi⟩
    | inr last =>
      cases last
      exact ⟨Nat.le_succ_of_le prev.1, Nat.le_refl _⟩
  · intro h
    refine ⟨?_, h.2⟩
    cases Nat.eq_or_lt_of_le h.1.2 with
    | inl eq => exact Or.inr eq
    | inr lt => exact Or.inl ((prev.2 i).mpr ⟨h.1.1, Nat.le_of_lt_succ lt⟩)

/-- The first passing candidate is minimal even if later candidates fail. -/
theorem stepMin (A : Nat → Nat → Bool) (safe : Safe A) (k m : Nat)
    (prev : Suffix (K A k) m k) :
    let j := (step (A (k + 1)) m (k + 1)).1
    K A (k + 1) j ∧ ∀ i, K A (k + 1) i → j ≤ i := by
  -- Rebuild exact fuel by induction to avoid the library lemma's propext.
  have exactFuel : ∀ a b : Nat, a ≤ b → a + (b - a) = b := by
    intro a
    induction a with
    | zero => intro b _; exact Nat.zero_add b
    | succ a ih =>
      intro b le
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a le)
      | succ b =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add, ih b (Nat.le_of_succ_le_succ le)]
  have endpt := exactFuel _ _ (Nat.le_succ_of_le prev.1)
  have ok : A (k + 1) (m + (k + 1 - m)) = true := by rw [endpt]; exact safe k
  obtain ⟨lo, hi, pass, failed, _⟩ := scanSpec (A (k + 1)) m (k + 1 - m) ok
  refine ⟨(candidates A k m prev _).mpr ⟨⟨lo, Nat.le_trans hi (Nat.le_of_eq endpt)⟩,
    pass⟩, ?_⟩
  intro i h
  obtain ⟨bounds, yes⟩ := (candidates A k m prev i).mp h
  apply Nat.le_of_not_gt
  intro lt
  exact Bool.noConfusion ((failed i bounds.1 lt).symm.trans yes)

/-- The scan alone makes no claim about unqueried positions. -/
theorem suffixIff (A : Nat → Nat → Bool) (safe : Safe A) (k m : Nat)
    (prev : Suffix (K A k) m k) :
    let j := (step (A (k + 1)) m (k + 1)).1
    Suffix (K A (k + 1)) j (k + 1) ↔ NoHoles (A (k + 1)) j (k + 1) := by
  obtain ⟨hit, least⟩ := stepMin A safe k m prev
  obtain ⟨bounds, _⟩ := (candidates A k m prev _).mp hit
  constructor
  · intro suff i lo hi
    exact ((candidates A k m prev i).mp ((suff.2 i).mpr ⟨lo, hi⟩)).2
  · intro tail
    refine ⟨bounds.2, ?_⟩
    intro i
    constructor
    · intro h
      exact ⟨least i h, ((candidates A k m prev i).mp h).1.2⟩
    · intro h
      exact (candidates A k m prev i).mpr
        ⟨⟨Nat.le_trans bounds.1 h.1, h.2⟩, tail i h.1 h.2⟩

/-- On promised inputs the walk makes n successful probes and exactly as many
    failed probes as the final minimum. This excludes validating the promise. -/
theorem walkBound (A : Nat → Nat → Bool) (safe : Safe A) (n : Nat)
    (promise : ∀ k, k ≤ n → ∃ m, Suffix (K A k) m k) :
    Suffix (K A n) (walk A n).1 n ∧ (walk A n).2 = n + (walk A n).1 ∧
    (walk A n).2 ≤ n + n := by
  induction n with
  | zero =>
    refine ⟨⟨Nat.le_refl _, ?_⟩, rfl, Nat.le_refl _⟩
    intro i
    exact ⟨fun eq => ⟨Nat.zero_le _, Nat.le_of_eq eq⟩,
      fun h => Nat.le_antisymm h.2 (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨prev, total, _⟩ := ih (fun i le => promise i (Nat.le_succ_of_le le))
    let m := (walk A k).1
    let q := step (A (k + 1)) m (k + 1)
    obtain ⟨hit, least⟩ := stepMin A safe k m prev
    obtain ⟨a, actual⟩ := promise (k + 1) (Nat.le_refl _)
    have eq : q.1 = a := Nat.le_antisymm
      (least a ((actual.2 a).mpr ⟨Nat.le_refl _, actual.1⟩)) ((actual.2 q.1).mp hit).1
    have succ : Suffix (K A (k + 1)) q.1 (k + 1) := by rw [eq]; exact actual
    have exactFuel : ∀ a b : Nat, a ≤ b → a + (b - a) = b := by
      intro a
      induction a with
      | zero => intro b _; exact Nat.zero_add b
      | succ a ih =>
        intro b le
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero a le)
        | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add, ih b (Nat.le_of_succ_le_succ le)]
    have endpt := exactFuel _ _ (Nat.le_succ_of_le prev.1)
    have ok : A (k + 1) (m + (k + 1 - m)) = true := by rw [endpt]; exact safe k
    have probes : m + q.2 = q.1 + 1 :=
      (scanSpec (A (k + 1)) m (k + 1 - m) ok).2.2.2.2
    have sum : (walk A (k + 1)).2 = k + 1 + (walk A (k + 1)).1 := by
      change (walk A k).2 + q.2 = k + 1 + q.1
      rw [total, Nat.add_assoc]
      exact (congrArg (Nat.add k) probes).trans (Nat.succ_add k q.1).symm
    exact ⟨succ, sum, Nat.le_trans (Nat.le_of_eq sum) (Nat.add_le_add_left succ.1 _)⟩

end ReachScan

#print axioms ReachScan.scanSpec
#print axioms ReachScan.candidates
#print axioms ReachScan.stepMin
#print axioms ReachScan.suffixIff
#print axioms ReachScan.walkBound
