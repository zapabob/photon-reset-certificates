/- Failure-dependent Holm families on 180 equally likely atoms.
   Each score is the numerator of a fraction with denominator 180. -/
namespace Holm180

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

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

def start (i : Nat) : Nat := if i < 3 then 3 * i else i + 6
def width (i : Nat) : Nat := if i < 3 then 3 else 1
def low (i x : Nat) : Bool := decide (start i ≤ x) && decide (x < start i + width i)
def raw (i x : Nat) : Nat := if low i x then width i else 180

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if p n then allBelow p n else false

theorem each (p : Nat → Bool) (n : Nat) :
    allBelow p n = true → ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    intro h i hi
    cases e : p n with
    | false => rw [allBelow, e] at h; contradiction
    | true =>
      rw [allBelow, e] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt => exact ih h i lt
      | inr eq => rw [eq]; exact e

theorem support (i : Nat) (hi : i < 9) : count (low i) 180 = width i := by
  let p := fun j => decide (count (low j) 180 = width j)
  have check : allBelow p 9 = true := by decide
  exact of_decide_eq_true (each p 9 check i hi)

def early (x : Nat) : Bool := decide (x < 9)
def active (small : Bool) (i : Nat) : Bool := if small then decide (i < 3) else true
def filled (i x : Nat) : Nat := if active (early x) i then raw i x else 180
def tail (v : Nat → Nat) (a b x : Nat) : Bool := decide (v x * b ≤ 180 * a)

/-- Any pointwise increase of this null p-value remains super-uniform.
    For a/b the conclusion is a cross product, so no division occurs. -/
theorem dominated (i : Nat) (hi : i < 9) (v : Nat → Nat) (dom : ∀ x, raw i x ≤ v x)
    (a b : Nat) : count (tail v a b) 180 * b ≤ 180 * a := by
  let p := tail v a b
  cases Nat.decLe (180 * b) (180 * a) with
  | isTrue large => exact Nat.le_trans (Nat.mul_le_mul_right b (bounded p 180)) large
  | isFalse small =>
    have level (x : Nat) (h : p x = true) : raw i x * b ≤ 180 * a :=
      Nat.le_trans (Nat.mul_le_mul_right b (dom x)) (of_decide_eq_true h)
    have sub (x : Nat) (h : p x = true) : low i x = true := by
      have le := level x h
      cases e : low i x with
      | true => rfl
      | false => rw [raw, e] at le; exact False.elim (small le)
    cases Nat.decLt 0 (count p 180) with
    | isFalse empty =>
      exact Nat.le_trans (Nat.mul_le_mul_right b (Nat.le_of_not_gt empty))
        (by rw [Nat.zero_mul]; exact Nat.zero_le _)
    | isTrue more =>
      obtain ⟨x, _, hx⟩ := (hit p 180).mp more
      have h := level x hx
      rw [raw, sub x hx] at h
      have bound := subset p (low i) sub 180
      rw [support i hi] at bound
      exact Nat.le_trans (Nat.mul_le_mul_right b bound) h

theorem superUniform (i : Nat) (hi : i < 9) (a b : Nat) :
    count (tail (raw i) a b) 180 * b ≤ 180 * a ∧
    count (tail (filled i) a b) 180 * b ≤ 180 * a := by
  refine ⟨dominated i hi (raw i) (fun _ => Nat.le_refl _) a b, ?_⟩
  apply dominated i hi
  intro x
  have h : width i ≤ 180 := by unfold width; split <;> decide
  unfold filled
  split
  · exact Nat.le_refl _
  · unfold raw; split
    · exact h
    · exact Nat.le_refl _

def family (small : Bool) : Nat := if small then 3 else 9
def cut (small : Bool) : Nat := if small then 3 else 1

theorem cardinality (small : Bool) : count (active small) 9 = family small := by
  cases small <;> decide

theorem threshold (small : Bool) (z : Nat) :
    z ≤ cut small ↔ family small * z ≤ 9 := by
  have h : family small * cut small = 9 := by cases small <;> decide
  have pos : 0 < family small := by cases small <;> decide
  rw [← h]
  exact ⟨Nat.mul_le_mul_left _, fun le => Nat.le_of_mul_le_mul_left le pos⟩

def first (shrink : Bool) (x : Nat) : Bool :=
  decide (0 < count (fun i => decide (filled i x ≤ cut (shrink && early x))) 9)

theorem firstIff (shrink : Bool) (x : Nat) :
    first shrink x = true ↔ ∃ i, i < 9 ∧ family (shrink && early x) * filled i x ≤ 9 := by
  constructor
  · intro yes
    obtain ⟨i, hi, le⟩ := (hit _ 9).mp (of_decide_eq_true yes)
    exact ⟨i, hi, (threshold _ _).mp (of_decide_eq_true le)⟩
  · intro w
    obtain ⟨i, hi, le⟩ := w
    apply decide_eq_true
    exact (hit _ 9).mpr ⟨i, hi, decide_eq_true ((threshold _ _).mpr le)⟩

theorem firstMinimum (shrink : Bool) (x m : Nat) (hm : m < 9)
    (least : ∀ i, i < 9 → filled m x ≤ filled i x) :
    first shrink x = true ↔ family (shrink && early x) * filled m x ≤ 9 := by
  constructor
  · intro yes
    obtain ⟨i, hi, le⟩ := (firstIff shrink x).mp yes
    exact Nat.le_trans (Nat.mul_le_mul_left _ (least i hi)) le
  · intro le
    exact (firstIff shrink x).mpr ⟨m, hm, le⟩

theorem changedCount : count (first true) 180 = 15 := by decide
theorem fixedCount : count (first false) 180 = 6 := by decide

theorem sizeViolation :
    180 < count (first true) 180 * 20 ∧ count (first false) 180 * 20 < 180 := by
  rw [changedCount, fixedCount]
  decide

theorem twoHits (p : Nat → Bool) {n i j : Nat} (sep : i < j) (hj : j < n)
    (left : p i = true) (right : p j = true) : 2 ≤ count p n := by
  have before : 0 < count p j := (hit p _).mpr ⟨i, sep, left⟩
  apply Nat.le_trans _ (extend p hj)
  rw [count, right]
  exact Nat.succ_le_succ before

/-- A distinct partner with the same absolute statistic suffices. -/
theorem oppositeTail (n i : Nat) (score rev : Nat → Nat) (hi : i < n)
    (inside : rev i < n) (other : rev i ≠ i) (sym : score (rev i) = score i) :
    2 ≤ count (fun j => decide (score i ≤ score j)) n := by
  let p := fun j => decide (score i ≤ score j)
  have self : p i = true := decide_eq_true (Nat.le_refl _)
  have mate : p (rev i) = true := decide_eq_true (Nat.le_of_eq sym.symm)
  cases Nat.decLt i (rev i) with
  | isTrue lt => exact twoHits p lt inside self mate
  | isFalse ge =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_not_gt ge) with
    | inl lt => exact twoHits p lt hi mate self
    | inr eq => exact False.elim (other eq)

theorem pairedFloor (n : Nat) (lo : 2 ≤ n) : 512 ≤ n * 256 := by
  exact Nat.mul_le_mul_right 256 lo

/-- Assigning 5% twice. Each family has its own first Holm threshold. -/
def portion (offset size t x : Nat) : Bool :=
  decide (0 < count (fun j => decide (filled (offset + j) x ≤ t)) size)

def splitFirst (x : Nat) : Bool := portion 0 3 3 x || portion 3 6 1 x

theorem sixThreshold (z : Nat) : z ≤ 1 ↔ 6 * z ≤ 9 := by
  constructor
  · intro le
    exact Nat.le_trans (Nat.mul_le_mul_left 6 le) (by decide)
  · intro le
    apply Nat.le_of_not_gt
    intro more
    have h : 6 * 2 ≤ 9 := Nat.le_trans (Nat.mul_le_mul_left 6 more) le
    exact (by decide : ¬ (6 * 2 ≤ (9 : Nat))) h

theorem portionIff (offset size t x : Nat) (test : ∀ z : Nat, z ≤ t ↔ size * z ≤ 9) :
    portion offset size t x = true ↔
    ∃ j, j < size ∧ size * filled (offset + j) x ≤ 9 := by
  constructor
  · intro yes
    obtain ⟨j, hj, le⟩ := (hit _ size).mp (of_decide_eq_true yes)
    exact ⟨j, hj, (test _).mp (of_decide_eq_true le)⟩
  · intro w
    obtain ⟨j, hj, le⟩ := w
    apply decide_eq_true
    exact (hit _ size).mpr ⟨j, hj, decide_eq_true ((test _).mpr le)⟩

theorem splitIff (x : Nat) :
    splitFirst x = true ↔
    (∃ j, j < 3 ∧ 3 * filled (0 + j) x ≤ 9) ∨
    (∃ j, j < 6 ∧ 6 * filled (3 + j) x ≤ 9) := by
  have q := portionIff 0 3 3 x (threshold true)
  have t := portionIff 3 6 1 x sixThreshold
  constructor
  · intro h
    unfold splitFirst at h
    cases e : portion 0 3 3 x with
    | true => exact Or.inl (q.mp e)
    | false => rw [e] at h; exact Or.inr (t.mp h)
  · intro h
    unfold splitFirst
    cases h with
    | inl hq => rw [q.mpr hq]; rfl
    | inr ht => rw [t.mpr ht]; cases portion 0 3 3 x <;> rfl

theorem qualityCount : count (portion 0 3 3) 180 = 9 := by decide
theorem timingCount : count (portion 3 6 1) 180 = 6 := by decide
theorem splitCount : count splitFirst 180 = 15 := by decide

theorem splitViolation :
    count (portion 0 3 3) 180 * 20 = 180 ∧
    count (portion 3 6 1) 180 * 20 < 180 ∧
    180 < count splitFirst 180 * 20 := by
  rw [qualityCount, timingCount, splitCount]
  decide

/-- The denominator is written as 2*(40*100) in both systems. -/
theorem pairedFloor8000 (n : Nat) (lo : 2 ≤ n) : 2 * (40 * 100) ≤ n * (40 * 100) :=
  Nat.mul_le_mul_right _ lo

end Holm180

#print axioms Holm180.bounded
#print axioms Holm180.subset
#print axioms Holm180.extend
#print axioms Holm180.hit
#print axioms Holm180.each
#print axioms Holm180.support
#print axioms Holm180.dominated
#print axioms Holm180.superUniform
#print axioms Holm180.cardinality
#print axioms Holm180.threshold
#print axioms Holm180.firstIff
#print axioms Holm180.firstMinimum
#print axioms Holm180.changedCount
#print axioms Holm180.fixedCount
#print axioms Holm180.sizeViolation
#print axioms Holm180.twoHits
#print axioms Holm180.oppositeTail
#print axioms Holm180.pairedFloor
#print axioms Holm180.sixThreshold
#print axioms Holm180.portionIff
#print axioms Holm180.splitIff
#print axioms Holm180.qualityCount
#print axioms Holm180.timingCount
#print axioms Holm180.splitCount
#print axioms Holm180.splitViolation
#print axioms Holm180.pairedFloor8000
