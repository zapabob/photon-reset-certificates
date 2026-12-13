/- Strong control for a fixed finite Holm family with arbitrary missing values. -/
namespace HolmControl

def bit : Bool → Nat
  | true => 1
  | false => 0

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count p n + bit (p n)

theorem bounded (p : Nat → Bool) (n : Nat) : count p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h : bit (p n) ≤ 1 := by cases p n <;> decide
    exact Nat.add_le_add ih h

theorem subset (p q : Nat → Bool) (h : ∀ i, p i = true → q i = true)
    (n : Nat) : count p n ≤ count q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have b : bit (p n) ≤ bit (q n) := by
      cases e : p n with
      | false => exact Nat.zero_le _
      | true => rw [h n e]; exact Nat.le_refl _
    exact Nat.add_le_add ih b

theorem extend (p : Nat → Bool) {m n : Nat} (le : m ≤ n) : count p m ≤ count p n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem hit (p : Nat → Bool) (n : Nat) :
    0 < count p n ↔ ∃ i, i < n ∧ p i = true := by
  constructor
  · induction n with
    | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro h
      cases e : p n with
      | true => exact ⟨n, Nat.lt_succ_self _, e⟩
      | false =>
        rw [count, e] at h
        obtain ⟨i, hi, v⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi, v⟩
  · intro witness
    obtain ⟨i, hi, v⟩ := witness
    apply Nat.lt_of_lt_of_le _ (extend p hi)
    rw [count, v]
    exact Nat.zero_lt_succ _

theorem subsetOn (p q : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → p i = true → q i = true) : count p n ≤ count q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have b : bit (p n) ≤ bit (q n) := by
      cases e : p n with
      | false => exact Nat.zero_le _
      | true => rw [h n (Nat.lt_succ_self n) e]; exact Nat.le_refl _
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) b

/-- Find a minimizer on a nonempty event, retaining all ties. -/
theorem minimumOn (p : Nat → Bool) (score : Nat → Nat) (n : Nat) (pos : 0 < count p n) :
    ∃ j, j < n ∧ p j = true ∧ (∀ i, i < n → p i = true → score j ≤ score i) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ n ih =>
    cases Nat.eq_zero_or_pos (count p n) with
    | inl empty =>
      have e : p n = true := by
        cases h : p n with
        | true => rfl
        | false =>
          rw [count, empty, h] at pos
          exact False.elim (Nat.not_lt_zero _ pos)
      refine ⟨n, Nat.lt_succ_self _, e, ?_⟩
      intro i hi pi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt =>
        have more := (hit p n).mpr ⟨i, lt, pi⟩
        rw [empty] at more
        exact False.elim (Nat.not_lt_zero _ more)
      | inr eq => rw [eq]; exact Nat.le_refl _
    | inr more =>
      obtain ⟨j, hj, pj, best⟩ := ih more
      cases Nat.decLe (score j) (score n) with
      | isTrue le =>
        refine ⟨j, Nat.lt_succ_of_lt hj, pj, ?_⟩
        intro i hi pi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl lt => exact best i lt pi
        | inr eq => rw [eq]; exact le
      | isFalse gt =>
        cases e : p n with
        | true =>
          refine ⟨n, Nat.lt_succ_self _, e, ?_⟩
          intro i hi pi
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl lt => exact Nat.le_trans (Nat.le_of_not_le gt) (best i lt pi)
          | inr eq => rw [eq]; exact Nat.le_refl _
        | false =>
          refine ⟨j, Nat.lt_succ_of_lt hj, pj, ?_⟩
          intro i hi pi
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl lt => exact best i lt pi
          | inr eq => rw [eq, e] at pi; contradiction

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => total f m + f m

theorem addColumn (p : Nat → Nat → Bool) (m n : Nat) :
    total (fun i => count (p i) (n + 1)) m =
      total (fun i => count (p i) n) m + count (fun i => p i n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, ih, total, count, count]
    exact Nat.add_add_add_comm _ _ _ _

theorem unionBound (p : Nat → Nat → Bool) (q : Nat → Bool) (m n : Nat)
    (cover : ∀ x, x < n → q x = true → ∃ i, i < m ∧ p i x = true) :
    count q n ≤ total (fun i => count (p i) n) m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have b : bit (q n) ≤ count (fun i => p i n) m := by
      cases e : q n with
      | false => exact Nat.zero_le _
      | true => exact (hit _ _).mpr (cover n (Nat.lt_succ_self _) e)
    rw [addColumn]
    exact Nat.add_le_add (ih (fun x hx => cover x (Nat.lt_succ_of_lt hx))) b

theorem sumBits (f : Nat → Nat) (p : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → f i ≤ bit (p i)) : total f m ≤ count p m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self _))

theorem atMostOne (p : Nat → Bool) (target n : Nat) (enabled : Bool)
    (h : ∀ i, p i = true → i = target ∧ enabled = true) :
    count p n ≤ bit enabled := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases e : p n with
    | false => rw [count, e]; exact ih
    | true =>
      obtain ⟨eq, ok⟩ := h n e
      have empty : count p n = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨i, lt, pi⟩ := (hit p n).mp pos
        exact (Nat.ne_of_lt lt) ((h i pi).1.trans eq.symm)
      rw [count, empty, e, ok]
      exact Nat.le_refl _

/-- Every test occurs in the ranking. The proof only needs surjectivity. -/
theorem rankedCount (truth : Nat → Bool) (order : Nat → Nat) (m : Nat)
    (onto : ∀ i, i < m → ∃ j, j < m ∧ order j = i) :
    count truth m ≤ count (fun j => truth (order j)) m := by
  let p := fun j i => if truth (order j) then decide (i = order j) else false
  have cover (i : Nat) (hi : i < m) (ok : truth i = true) : ∃ j, j < m ∧ p j i = true := by
    obtain ⟨j, hj, eq⟩ := onto i hi
    refine ⟨j, hj, ?_⟩
    unfold p
    rw [eq, ok]
    exact decide_eq_true (Eq.refl _)
  apply Nat.le_trans (unionBound p truth m m cover)
  apply sumBits
  intro j _
  apply atMostOne _ (order j)
  intro i pi
  unfold p at pi
  cases e : truth (order j) with
  | false => rw [e] at pi; contradiction
  | true => rw [e] at pi; exact ⟨of_decide_eq_true pi, rfl⟩

theorem subLower (a b c : Nat) (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing c with
  | zero => exact h
  | succ b ih =>
    cases c with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ c => rw [Nat.succ_sub_succ_eq_sub]; exact ih c (Nat.le_of_succ_le_succ h)

theorem timesAdd (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
    exact Nat.add_add_add_comm _ _ _ _

theorem timesAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_comm a (b * c + b), timesAdd,
      Nat.mul_comm (b * c) a, Nat.mul_comm b a]

theorem suffix (p : Nat → Bool) (r m : Nat) (hr : r ≤ m) (empty : count p r = 0) :
    count p m ≤ m - r := by
  apply subLower
  induction hr with
  | refl => rw [empty, Nat.zero_add]; exact Nat.le_refl _
  | @step m _ ih =>
    have b : bit (p m) ≤ 1 := by cases p m <;> decide
    rw [count, Nat.add_right_comm]
    exact Nat.add_le_add ih b

/-- Locate the earliest true test through a rejected rank, including that rank. -/
theorem firstTrue (truth : Nat → Bool) (order : Nat → Nat) (m r : Nat)
    (onto : ∀ i, i < m → ∃ j, j < m ∧ order j = i) (hr : r < m)
    (ok : truth (order r) = true) :
    ∃ j, j ≤ r ∧ truth (order j) = true ∧
      count (fun i => truth (order i)) j = 0 ∧ count truth m ≤ m - j := by
  let p := fun i => truth (order i)
  have pos := (hit p (r + 1)).mpr ⟨r, Nat.lt_succ_self _, ok⟩
  obtain ⟨j, hj, pj, best⟩ := minimumOn p (fun i => i) _ pos
  have empty : count p j = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro more
    obtain ⟨i, hi, pi⟩ := (hit p j).mp more
    exact (Nat.not_lt_of_le (best i (Nat.lt_trans hi hj) pi)) hi
  exact ⟨j, Nat.le_of_lt_succ hj, pj, empty, Nat.le_trans (rankedCount truth order m onto)
    (suffix p j m (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_of_lt hr)) empty)⟩

/-- An order over the entire fixed family. Ties may be broken arbitrarily. -/
structure Ranked (m : Nat) (score order : Nat → Nat) : Prop where
  inside : ∀ j, j < m → order j < m
  onto : ∀ i, i < m → ∃ j, j < m ∧ order j = i
  sorted : ∀ i j, i ≤ j → j < m → score (order i) ≤ score (order j)

/-- All zero-based comparisons before the indicated length must pass. -/
def through (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | r + 1 => if p r then through p r else false

theorem throughIff (p : Nat → Bool) (r : Nat) :
    through p r = true ↔ ∀ j, j < r → p j = true := by
  induction r with
  | zero =>
    constructor
    · intro _ j hj; exact False.elim (Nat.not_lt_zero _ hj)
    · intro _; rfl
  | succ r ih =>
    constructor
    · intro done j hj
      cases e : p r with
      | false => rw [through, e] at done; contradiction
      | true =>
        rw [through, e] at done
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl lt => exact ih.mp done j lt
        | inr eq => rw [eq]; exact e
    · intro all
      rw [through, all r (Nat.lt_succ_self _)]
      exact ih.mpr (fun j hj => all j (Nat.lt_succ_of_lt hj))

def comparison (m d : Nat) (score order : Nat → Nat) (j : Nat) : Bool :=
  decide (score (order j) * (20 * (m - j)) ≤ d)

def bad (m d : Nat) (truth : Nat → Bool) (score order : Nat → Nat) : Bool :=
  decide (0 < count (fun r => if truth (order r) then
    through (comparison m d score order) (r + 1) else false) m)

theorem badIff (m d : Nat) (truth : Nat → Bool) (score order : Nat → Nat) :
    bad m d truth score order = true ↔
    ∃ r, r < m ∧ truth (order r) = true ∧
      (∀ j, j ≤ r → score (order j) * (20 * (m - j)) ≤ d) := by
  constructor
  · intro err
    obtain ⟨r, hr, pass⟩ := (hit _ m).mp (of_decide_eq_true err)
    cases e : truth (order r) with
    | false => rw [e] at pass; contradiction
    | true =>
      rw [e] at pass
      refine ⟨r, hr, e, ?_⟩
      intro j hj
      exact of_decide_eq_true ((throughIff (comparison m d score order) (r+1)).mp pass j
        (Nat.lt_succ_of_le hj))
  · intro witness
    obtain ⟨r, hr, e, passes⟩ := witness
    apply decide_eq_true
    apply (hit _ m).mpr
    refine ⟨r, hr, ?_⟩
    rw [e]
    apply (throughIff _ _).mpr
    intro j hj
    exact decide_eq_true (passes j (Nat.le_of_lt_succ hj))

theorem firstThreshold (m d : Nat) (truth : Nat → Bool) (score order : Nat → Nat)
    (ranking : Ranked m score order) (err : bad m d truth score order = true) :
    ∃ i, i < m ∧ truth i = true ∧ score i * (20 * count truth m) ≤ d := by
  obtain ⟨r, hr, ok, passes⟩ := (badIff m d truth score order).mp err
  obtain ⟨j, hj, pj, _, left⟩ := firstTrue truth order m r ranking.onto hr ok
  exact ⟨order j, ranking.inside j (Nat.lt_of_le_of_lt hj hr), pj,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ left)) (passes j hj)⟩

def tail (d : Nat) (v : Nat → Nat) (a b x : Nat) : Bool := decide (v x * b ≤ d * a)

def UniformP (n d : Nat) (v : Nat → Nat) : Prop :=
  ∀ a b, 0 < b → count (tail d v a b) n * b ≤ n * a

def fill (d : Nat) (raw : Nat → Nat → Nat) (missing : Nat → Nat → Bool) (i x : Nat) : Nat :=
  if missing i x then d else raw i x

theorem fillValid (n d : Nat) (raw : Nat → Nat → Nat) (missing : Nat → Nat → Bool) (i : Nat)
    (range : ∀ x, x < n → raw i x ≤ d) (valid : UniformP n d (raw i)) :
    UniformP n d (fill d raw missing i) := by
  intro a b pos
  apply Nat.le_trans _ (valid a b pos)
  apply Nat.mul_le_mul_right
  apply subsetOn
  intro x hx ok
  have le : raw i x ≤ fill d raw missing i x := by
    unfold fill
    cases missing i x with
    | true => exact range x hx
    | false => exact Nat.le_refl _
  exact decide_eq_true (Nat.le_trans (Nat.mul_le_mul_right b le) (of_decide_eq_true ok))

theorem scaledSum (f : Nat → Nat) (truth : Nat → Bool) (m n b : Nat)
    (h : ∀ i, i < m → f i * b ≤ bit (truth i) * n) :
    total f m * b ≤ count truth m * n := by
  induction m with
  | zero => rw [total, count, Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl _
  | succ m ih =>
    rw [total, count, timesAdd, timesAdd]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self _))

def qualifies (k d : Nat) (truth : Nat → Bool) (v : Nat → Nat → Nat) (i x : Nat) : Bool :=
  if truth i then decide (v i x * (20 * k) ≤ d) else false

theorem marginal (n d k : Nat) (truth : Nat → Bool) (v : Nat → Nat → Nat) (i : Nat)
    (pos : 0 < k) (valid : truth i = true → UniformP n d (v i)) :
    count (qualifies k d truth v i) n * (20 * k) ≤ bit (truth i) * n := by
  cases e : truth i with
  | true =>
    have le := valid e 1 (20 * k) (Nat.mul_pos (by decide) pos)
    rw [Nat.mul_one] at le
    rw [show bit true = 1 from rfl, Nat.one_mul]
    apply Nat.le_trans _ le
    apply Nat.mul_le_mul_right
    apply subsetOn
    intro x _ ok
    unfold qualifies at ok
    rw [e] at ok
    unfold tail
    rw [Nat.mul_one]
    exact ok
  | false =>
    have empty : count (qualifies k d truth v i) n = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro more
      obtain ⟨x, _, hx⟩ := (hit _ n).mp more
      unfold qualifies at hx
      rw [e] at hx
      contradiction
    rw [empty, Nat.zero_mul]
    exact Nat.zero_le _

def errorEvent (m d : Nat) (truth : Nat → Bool) (v order : Nat → Nat → Nat) (x : Nat) : Bool :=
  bad m d truth (fun i => v i x) (order x)

/-- Arbitrary dependence and missingness. Each true marginal is valid before filling. -/
theorem strong (m n d : Nat) (truth : Nat → Bool) (raw order : Nat → Nat → Nat)
    (missing : Nat → Nat → Bool) (_atoms : 0 < n) (_den : 0 < d) (pos : 0 < count truth m)
    (range : ∀ i, i < m → ∀ x, x < n → raw i x ≤ d)
    (valid : ∀ i, i < m → truth i = true → UniformP n d (raw i))
    (ranked : ∀ x, x < n → Ranked m (fun i => fill d raw missing i x) (order x)) :
    count (errorEvent m d truth (fill d raw missing) order) n * 20 ≤ n := by
  let v := fill d raw missing
  let k := count truth m
  let p := qualifies k d truth v
  let q := errorEvent m d truth v order
  have cover (x : Nat) (hx : x < n) (err : q x = true) : ∃ i, i < m ∧ p i x = true := by
    obtain ⟨i, hi, ok, small⟩ := firstThreshold m d truth _ _ (ranked x hx) err
    refine ⟨i, hi, ?_⟩
    unfold p qualifies
    rw [ok]
    exact decide_eq_true small
  have one (i : Nat) (hi : i < m) : count (p i) n * (20 * k) ≤ bit (truth i) * n :=
    marginal n d k truth v i pos (fun ok => fillValid n d raw missing i (range i hi) (valid i hi ok))
  have all : count q n * (20 * k) ≤ k * n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (unionBound p q m n cover))
      (scaledSum _ truth m n _ one)
  rw [← timesAssoc, Nat.mul_comm k n] at all
  exact Nat.le_of_mul_le_mul_right all pos

/-- A larger statistic is more extreme. Include the observed assignment and every tie. -/
def rank (n : Nat) (score : Nat → Nat) (x : Nat) : Nat :=
  count (fun y => decide (score x ≤ score y)) n

theorem rankValid (n : Nat) (score : Nat → Nat) : UniformP n n (rank n score) := by
  intro a b _
  let p := tail n (rank n score) a b
  cases Nat.eq_zero_or_pos (count p n) with
  | inl zero =>
    change count p n * b ≤ n * a
    rw [zero, Nat.zero_mul]
    exact Nat.zero_le _
  | inr pos =>
    obtain ⟨j, _, pj, best⟩ := minimumOn p score n pos
    have sub : count p n ≤ rank n score j := by
      apply subsetOn
      intro x hx px
      exact decide_eq_true (best x hx px)
    exact Nat.le_trans (Nat.mul_le_mul_right b sub) (of_decide_eq_true pj)

theorem strongRanks (m n : Nat) (truth : Nat → Bool) (scores order : Nat → Nat → Nat)
    (missing : Nat → Nat → Bool) (atoms : 0 < n) (pos : 0 < count truth m)
    (ranked : ∀ x, x < n →
      Ranked m (fun i => fill n (fun j => rank n (scores j)) missing i x) (order x)) :
    count (errorEvent m n truth (fill n (fun j => rank n (scores j)) missing) order) n * 20 ≤ n := by
  apply strong m n n truth _ order missing atoms atoms pos _ _ ranked
  · intro i _ x _; exact bounded _ _
  · intro i _ _; exact rankValid n (scores i)

/-- No true null in the fixed family. Only index bounds are needed here. -/
theorem noTrue (m d : Nat) (truth : Nat → Bool) (score order : Nat → Nat)
    (empty : count truth m = 0) (inside : ∀ j, j < m → order j < m) :
    bad m d truth score order = false := by
  cases e : bad m d truth score order with
  | false => rfl
  | true =>
    obtain ⟨r, hr, ok, _⟩ := (badIff m d truth score order).mp e
    have pos := (hit truth m).mpr ⟨order r, inside r hr, ok⟩
    rw [empty] at pos
    exact False.elim (Nat.not_lt_zero _ pos)

theorem zeroEvent (m n d : Nat) (truth : Nat → Bool) (v order : Nat → Nat → Nat)
    (empty : count truth m = 0) (inside : ∀ x, x < n → ∀ j, j < m → order x j < m) :
    ∀ x, x < n → errorEvent m d truth v order x = false := by
  intro x hx
  exact noTrue m d truth _ _ empty (inside x hx)

theorem zeroFWER (m n d : Nat) (truth : Nat → Bool) (v order : Nat → Nat → Nat)
    (empty : count truth m = 0) (inside : ∀ x, x < n → ∀ j, j < m → order x j < m) :
    count (errorEvent m d truth v order) n = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨x, hx, err⟩ := (hit _ n).mp pos
  rw [zeroEvent m n d truth v order empty inside x hx] at err
  contradiction

theorem strongAll (m n d : Nat) (truth : Nat → Bool) (raw order : Nat → Nat → Nat)
    (missing : Nat → Nat → Bool) (atoms : 0 < n) (den : 0 < d)
    (range : ∀ i, i < m → ∀ x, x < n → raw i x ≤ d)
    (valid : ∀ i, i < m → truth i = true → UniformP n d (raw i))
    (ranked : ∀ x, x < n → Ranked m (fun i => fill d raw missing i x) (order x)) :
    count (errorEvent m d truth (fill d raw missing) order) n * 20 ≤ n := by
  cases Nat.eq_zero_or_pos (count truth m) with
  | inl empty =>
    rw [zeroFWER m n d truth _ order empty (fun x hx => (ranked x hx).inside), Nat.zero_mul]
    exact Nat.zero_le _
  | inr pos => exact strong m n d truth raw order missing atoms den pos range valid ranked

theorem strongRanksAll (m n : Nat) (truth : Nat → Bool) (scores order : Nat → Nat → Nat)
    (missing : Nat → Nat → Bool) (atoms : 0 < n)
    (ranked : ∀ x, x < n →
      Ranked m (fun i => fill n (fun j => rank n (scores j)) missing i x) (order x)) :
    count (errorEvent m n truth (fill n (fun j => rank n (scores j)) missing) order) n * 20 ≤ n := by
  apply strongAll m n n truth _ order missing atoms atoms _ _ ranked
  · intro i _ x _; exact bounded _ _
  · intro i _ _; exact rankValid n (scores i)

end HolmControl

#print axioms HolmControl.bounded
#print axioms HolmControl.subset
#print axioms HolmControl.extend
#print axioms HolmControl.hit
#print axioms HolmControl.subsetOn
#print axioms HolmControl.minimumOn
#print axioms HolmControl.addColumn
#print axioms HolmControl.unionBound
#print axioms HolmControl.sumBits
#print axioms HolmControl.atMostOne
#print axioms HolmControl.rankedCount
#print axioms HolmControl.subLower
#print axioms HolmControl.timesAdd
#print axioms HolmControl.timesAssoc
#print axioms HolmControl.suffix
#print axioms HolmControl.firstTrue
#print axioms HolmControl.throughIff
#print axioms HolmControl.badIff
#print axioms HolmControl.firstThreshold
#print axioms HolmControl.fillValid
#print axioms HolmControl.scaledSum
#print axioms HolmControl.marginal
#print axioms HolmControl.strong
#print axioms HolmControl.rankValid
#print axioms HolmControl.strongRanks
#print axioms HolmControl.noTrue
#print axioms HolmControl.zeroEvent
#print axioms HolmControl.zeroFWER
#print axioms HolmControl.strongAll
#print axioms HolmControl.strongRanksAll
