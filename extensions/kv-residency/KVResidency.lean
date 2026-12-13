/-!
One QSA stream, serialized at completed kernel boundaries. An A is one
whole encoded cell (both K/V, every head, payload and scales). Each address
is a logical page and its offset in 0..3. We reason about natural-number
addresses, assuming index arithmetic in the implementation cannot wrap.
-/
namespace KVResidency

abbrev Address := Nat × Nat

structure Cache (A : Type) where
  host : Nat → Nat → A
  slot : Nat → Nat → A
  table : Nat → Option Nat

variable {A : Type} {P S : Nat} {c u v : Cache A} {p q s t i j : Nat}

structure Good (P S : Nat) (c : Cache A) : Prop where
  bounds : ∀ p s, c.table p = some s → p < P ∧ s < S
  unique : ∀ p q s, c.table p = some s → c.table q = some s → p = q
  fresh : ∀ p s, c.table p = some s → ∀ i, i < 4 → c.slot s i = c.host p i

theorem empty (h g : Nat → Nat → A) :
    Good P S (⟨h, g, fun _ => none⟩ : Cache A) :=
  ⟨fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => nomatch e⟩

-- A synchronized append writes the very same encoded payload to both
-- locations on a hit. A miss changes only the host cell.
def writeCell (c : Cache A) (p i : Nat) (x : A) : Cache A :=
  ⟨fun q j => if q = p ∧ j = i then x else c.host q j,
   fun s j => if c.table p = some s ∧ j = i then x else c.slot s j,
   c.table⟩

theorem hitWrite (h : c.table p = some s) (x : A) :
    (writeCell c p i x).host p i = x ∧ (writeCell c p i x).slot s i = x :=
  ⟨ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨h, rfl⟩⟩

theorem missWrite (h : c.table p = none) (x : A) :
    (writeCell c p i x).host p i = x ∧
    ∀ s j, (writeCell c p i x).slot s j = c.slot s j :=
  ⟨ite_eq_left ⟨rfl, rfl⟩, fun _ _ => ite_eq_right (fun k => Option.some_ne_none _ (k.1.symm.trans h))⟩

theorem writeOther (g : Good P S c) (h : c.table q = some t)
    (outside : q ≠ p ∨ j ≠ i) (x : A) :
    (writeCell c p i x).host q j = c.host q j ∧
    (writeCell c p i x).slot t j = c.slot t j := by
  have diff : ¬ (q = p ∧ j = i) := fun k => outside.elim (· k.1) (· k.2)
  exact ⟨ite_eq_right diff, ite_eq_right (fun k => diff ⟨g.unique q p t h k.1, k.2⟩)⟩

theorem writeGood (g : Good P S c) (p i : Nat) (x : A) :
    Good P S (writeCell c p i x) := by
  refine ⟨g.bounds, g.unique, ?_⟩
  intro q t ht j hj
  have keep (diff : q ≠ p ∨ j ≠ i) :
      (writeCell c p i x).slot t j = (writeCell c p i x).host q j :=
    let f := writeOther g ht diff x
    f.2.trans ((g.fresh q t ht j hj).trans f.1.symm)
  cases decEq q p with
  | isFalse ne => exact keep (.inl ne)
  | isTrue eq =>
    subst q
    cases decEq j i with
    | isFalse ne => exact keep (.inr ne)
    | isTrue eq =>
      subst j
      have pair := hitWrite (c := c) (i := i) ht x
      exact pair.2.trans pair.1.symm

-- Evict the previous owner of s and install the entire page. This models
-- a completed transfer, never the transient state before the copy barrier.
def install (c : Cache A) (p s : Nat) : Cache A :=
  ⟨c.host, fun t => if t = s then c.host p else c.slot t,
   fun q => if q = p then some s else if c.table q = some s then none else c.table q⟩

theorem placed (c : Cache A) (p s : Nat) :
    (install c p s).table p = some s ∧ ∀ i, (install c p s).slot s i = c.host p i :=
  ⟨ite_eq_left rfl, fun i => congrArg (fun f : Nat → A => f i)
      (show (install c p s).slot s = c.host p from ite_eq_left rfl)⟩

theorem victimRemoved (ne : q ≠ p) (h : c.table q = some s) :
    (install c p s).table q = none :=
  (ite_eq_right ne).trans (ite_eq_left h)

theorem otherKept (ne : q ≠ p) (diff : t ≠ s) (h : c.table q = some t) :
    (install c p s).table q = some t ∧ (install c p s).slot t = c.slot t :=
  ⟨(ite_eq_right ne).trans ((ite_eq_right (fun eq => diff (Option.some.inj (h.symm.trans eq)))).trans h),
   ite_eq_right diff⟩

theorem classify (h : (install c p s).table q = some t) :
    (q = p ∧ t = s) ∨ (t ≠ s ∧ c.table q = some t) := by
  cases decEq q p with
  | isTrue e =>
    subst q
    exact .inl ⟨rfl, Option.some.inj (h.symm.trans (placed c p s).1)⟩
  | isFalse ne =>
    cases decEq (c.table q) (some s) with
    | isTrue e => exact nomatch (victimRemoved ne e).symm.trans h
    | isFalse n =>
      have old : c.table q = some t := ((ite_eq_right ne).trans (ite_eq_right n)).symm.trans h
      exact .inr ⟨fun eq => n (eq ▸ old), old⟩

theorem installGood (g : Good P S c) (hp : p < P) (hs : s < S) :
    Good P S (install c p s) := by
  constructor
  · intro q t h
    cases classify h with
    | inl pair => exact ⟨pair.1.symm ▸ hp, pair.2.symm ▸ hs⟩
    | inr pair => exact g.bounds q t pair.2
  · intro x y t hx hy
    cases classify hx with
    | inl a =>
      cases classify hy with
      | inl b => exact a.1.trans b.1.symm
      | inr b => exact False.elim (b.1 a.2)
    | inr a =>
      cases classify hy with
      | inl b => exact False.elim (a.1 b.2)
      | inr b => exact g.unique x y t a.2 b.2
  · intro q t h k hk
    cases classify h with
    | inl pair =>
      obtain ⟨rfl, rfl⟩ := pair
      exact (placed c q t).2 k
    | inr pair =>
      have e : (install c p s).slot t = c.slot t := ite_eq_right pair.1
      exact (congrArg (fun f => f k) e).trans (g.fresh q t pair.2 k hk)

-- Process a list from the tail. Slots serving its already resolved suffix
-- are protected. A hit leaves the data unchanged. A miss needs a legal
-- victim. No successful derivation is asserted for overload.
inductive Resolve (P S : Nat) (start : Cache A) :
    List Address → Cache A → Prop where
  | nil : Resolve P S start [] start
  | hit {xs u p i s} : Resolve P S start xs u → i < 4 → u.table p = some s →
      Resolve P S start ((p,i) :: xs) u
  | miss {xs u p i s} : Resolve P S start xs u → i < 4 → p < P → s < S →
      u.table p = none → (∀ a ∈ xs, u.table a.1 ≠ some s) →
      Resolve P S start ((p,i) :: xs) (install u p s)

def Ready (c : Cache A) (xs : List Address) :=
  ∀ a ∈ xs, a.2 < 4 ∧ ∃ s, c.table a.1 = some s

variable {xs : List Address}

theorem resolved (g : Good P S c) (r : Resolve P S c xs u) :
    Good P S u ∧ Ready u xs ∧ u.host = c.host := by
  induction r with
  | nil => exact ⟨g, fun _ h => (nomatch h), rfl⟩
  | hit _ hi h ih =>
    refine ⟨ih.1, ?_, ih.2.2⟩
    intro a mem
    cases mem with
    | head => exact ⟨hi, _, h⟩
    | tail _ hm => exact ih.2.1 a hm
  | @miss ys b p i s _ hi hp hs miss protect ih =>
    refine ⟨installGood ih.1 hp hs, ?_, ih.2.2⟩
    intro a mem
    cases mem with
    | head => exact ⟨hi, s, (placed b p s).1⟩
    | tail _ hm =>
      obtain ⟨off, t, ht⟩ := ih.2.1 a hm
      have ne : a.1 ≠ p := fun e => Option.some_ne_none t ((e ▸ ht : b.table p = some t).symm.trans miss)
      have diff : t ≠ s := fun e => protect a hm (e ▸ ht)
      exact ⟨off, t, (otherKept ne diff ht).1⟩

-- Including repeats and order. Missing pages propagate failure.
def readCell (c : Cache A) (a : Address) (ys : Option (List A)) :=
  (c.table a.1).bind (fun s => ys.map (fun rest => c.slot s a.2 :: rest))

def gather (c : Cache A) : List Address → Option (List A) :=
  List.foldr (readCell c) (some [])

def reference (c : Cache A) (xs : List Address) :=
  xs.map (fun a => c.host a.1 a.2)

theorem gathered (g : Good P S c) (ready : Ready c xs) :
    gather c xs = some (reference c xs) := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
    obtain ⟨hi, s, h⟩ := ready a (.head _)
    have tail := ih (fun b hb => ready b (.tail _ hb))
    change readCell c a (gather c ys) = _
    unfold readCell
    rw [h, tail]
    change some (c.slot s a.2 :: reference c ys) = _
    exact congrArg (fun x => some (x :: reference c ys)) (g.fresh _ _ h _ hi)

-- Any finite trace of legal writes and successful resolves.
inductive Trace (P S : Nat) (start : Cache A) : Cache A → Prop where
  | init : Trace P S start start
  | append {u : Cache A} {p i : Nat} (x : A) : Trace P S start u → p < P → i < 4 →
      Trace P S start (writeCell u p i x)
  | batch {u v : Cache A} {xs : List Address} : Trace P S start u → Resolve P S u xs v → Trace P S start v

theorem traceGood (g : Good P S c) (tr : Trace P S c u) : Good P S u := by
  induction tr with
  | init => exact g
  | append x _ _ _ ih => exact writeGood ih _ _ x
  | batch _ r ih => exact (resolved ih r).1

theorem sameOutput {B D E : Type} (g : Good P S c) (tr : Trace P S c u)
    (r : Resolve P S u xs v) (attention : List A → B) (downstream : D → B → E) (z : D) :
    (gather v xs).map (fun ys => downstream z (attention ys)) =
      some (downstream z (attention (reference u xs))) := by
  obtain ⟨gv, ready, same⟩ := resolved (traceGood g tr) r
  rw [gathered gv ready]
  unfold reference
  rw [same]
  rfl

theorem addressBound (hs : s < S) (hi : i < 4) : s * 4 + i < S * 4 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (s * 4))
    ((Nat.succ_mul s 4) ▸ Nat.mul_le_mul_right 4 hs : s * 4 + 4 ≤ S * 4)

theorem payload {bytes : Nat} (cap : S < P) (positive : 0 < bytes) :
    S * bytes < P * bytes := Nat.mul_lt_mul_of_pos_right cap positive

-- Four cells, two heads, two arrays, 256 INT8 codes and four 16-bit scales.
theorem pageBytes : 4 * 2 * 2 * (256 + 4 * 2) = 4224 := rfl

-- The byte counts concern GPU KV payload alone, per ten layers.
theorem exampleBytes :
    4 * 32768 = 131072 ∧ 4 * 5120 = 20480 ∧
    10 * 32768 * 4224 = 1384120320 ∧ 10 * 5120 * 4224 = 216268800 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Even charging one page per cell, without a locality assumption.
theorem twoQueryCapacity {a b : Nat} (ha : a ≤ 2051) (hb : b ≤ 2051) :
    a + b ≤ 4102 ∧ a + b ≤ 5120 :=
  ⟨Nat.add_le_add ha hb, Nat.le_trans (Nat.add_le_add ha hb) (by decide)⟩

-- Sum rows without assuming overlap. The caller supplies page counts,
-- including any partially filled or separately selected pages.
def pages (full extra : Nat → Nat) : Nat → Nat :=
  Nat.rec 0 (fun i acc => acc + (full i + extra i))

theorem pageCeiling (full extra : Nat → Nat) (n : Nat)
    (rows : ∀ i, i < n → full i ≤ 512 ∧ extra i ≤ 2) :
    pages full extra n ≤ n * 514 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have row := rows n (Nat.lt_succ_self n)
    have prev := ih (fun i h => rows i (Nat.lt_succ_of_lt h))
    rw [Nat.succ_mul]
    exact Nat.add_le_add prev (Nat.add_le_add row.1 row.2)

theorem eightQueryCapacity (full extra : Nat → Nat) (n : Nat) (hn : n ≤ 8)
    (rows : ∀ i, i < n → full i ≤ 512 ∧ extra i ≤ 2) :
    pages full extra n ≤ 4112 ∧ pages full extra n ≤ 5120 := by
  have h : pages full extra n ≤ 4112 :=
    Nat.le_trans (pageCeiling full extra n rows) (Nat.mul_le_mul_right 514 hn)
  exact ⟨h, Nat.le_trans h (by decide)⟩

#print axioms empty
#print axioms hitWrite
#print axioms missWrite
#print axioms writeOther
#print axioms writeGood
#print axioms placed
#print axioms victimRemoved
#print axioms otherKept
#print axioms classify
#print axioms installGood
#print axioms resolved
#print axioms gathered
#print axioms traceGood
#print axioms sameOutput
#print axioms addressBound
#print axioms payload
#print axioms pageBytes
#print axioms exampleBytes
#print axioms twoQueryCapacity
#print axioms pageCeiling
#print axioms eightQueryCapacity
end KVResidency
