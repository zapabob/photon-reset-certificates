import KVResidency

/-!
Capacity of the abstract serialized resolver. This proves existence of
a legal placement. No claim is made about a particular clock hand, CUDA
sweep bound, access pattern or victim policy. A cover may overestimate
the needed pages. Existence of one of length at most S expresses that
the number of distinct requested pages is at most S.
-/
namespace KVCapacity
open KVResidency

def Valid (P : Nat) (xs : List Address) : Prop :=
  ∀ a ∈ xs, a.1 < P ∧ a.2 < 4

def Fits (S : Nat) (xs : List Address) : Prop :=
  ∃ pages : List Nat, pages.length ≤ S ∧ ∀ a ∈ xs, a.1 ∈ pages

-- Either the requested tag does not occur or delete one occurrence.
-- Entries with every other tag are retained, including duplicates.
theorem trim (key : Nat → Option Nat) (tag : Option Nat) (ps : List Nat) :
    (∀ p ∈ ps, key p ≠ tag) ∨
    ∃ qs : List Nat, qs.length < ps.length ∧
      ∀ p ∈ ps, key p ≠ tag → p ∈ qs := by
  induction ps with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons p ps ih =>
    cases decEq (key p) tag with
    | isTrue eq =>
      refine .inr ⟨ps, Nat.lt_succ_self _, ?_⟩
      intro q mem diff
      cases mem with
      | head => exact False.elim (diff eq)
      | tail _ h => exact h
    | isFalse ne =>
      cases ih with
      | inl no =>
        apply Or.inl
        intro q mem
        cases mem with
        | head => exact ne
        | tail _ h => exact no q h
      | inr yes =>
        obtain ⟨qs, lt, keep⟩ := yes
        refine .inr ⟨p :: qs, Nat.succ_lt_succ lt, ?_⟩
        intro q mem diff
        cases mem with
        | head => exact .head _
        | tail _ h => exact .tail _ (keep q h diff)

-- Constructive finite pigeonhole principle, with optional slot labels.
theorem spare (key : Nat → Option Nat) (n : Nat) (ps : List Nat)
    (room : ps.length < n) :
    ∃ s, s < n ∧ ∀ p ∈ ps, key p ≠ some s := by
  induction n generalizing ps with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ n ih =>
    cases trim key (some n) ps with
    | inl no => exact ⟨n, Nat.lt_succ_self _, no⟩
    | inr yes =>
      obtain ⟨qs, lt, keep⟩ := yes
      obtain ⟨s, hs, free⟩ := ih qs (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ room))
      refine ⟨s, Nat.lt_succ_of_lt hs, ?_⟩
      intro p mem eq
      have diff : key p ≠ some n := fun h => Nat.ne_of_lt hs (Option.some.inj (eq.symm.trans h))
      exact free p (keep p mem diff) eq

-- The missing page itself occupies a place in the cover and cannot
-- occupy a slot. Thus even an exactly full cover leaves a legal victim.
theorem victim (key : Nat → Option Nat) (n : Nat) (ps : List Nat)
    (room : ps.length ≤ n) (p : Nat) (hp : p ∈ ps) (miss : key p = none) :
    ∃ s, s < n ∧ ∀ q ∈ ps, key q ≠ some s := by
  cases trim key none ps with
  | inl no => exact False.elim (no p hp miss)
  | inr yes =>
    obtain ⟨qs, lt, keep⟩ := yes
    obtain ⟨s, hs, free⟩ := spare key n qs (Nat.lt_of_lt_of_le lt room)
    refine ⟨s, hs, ?_⟩
    intro q mem eq
    exact free q (keep q mem (fun h => Option.some_ne_none s (eq.symm.trans h))) eq

variable {A : Type} {P S : Nat} {c : Cache A} {xs : List Address}

theorem resolveExists (c : Cache A) (valid : Valid P xs) (fit : Fits S xs) :
    ∃ u, Resolve P S c xs u := by
  induction xs with
  | nil => exact ⟨c, .nil⟩
  | cons a ys ih =>
    obtain ⟨p, i⟩ := a
    obtain ⟨hp, hi⟩ := valid (p,i) (.head _)
    obtain ⟨ps, room, cover⟩ := fit
    obtain ⟨b, r⟩ := ih (fun a h => valid a (.tail _ h))
      ⟨ps, room, fun a h => cover a (.tail _ h)⟩
    cases h : b.table p with
    | some s => exact ⟨b, .hit r hi h⟩
    | none =>
      obtain ⟨s, hs, safe⟩ := victim b.table S ps room p (cover (p,i) (.head _)) h
      exact ⟨install b p s, .miss r hi hp hs h (fun a ha => safe _ (cover a (.tail _ ha)))⟩

theorem coverByLength (xs : List Address) : Fits xs.length xs := by
  induction xs with
  | nil => exact ⟨[], Nat.le_refl 0, fun _ h => nomatch h⟩
  | cons a ys ih =>
    obtain ⟨ps, le, cover⟩ := ih
    refine ⟨a.1 :: ps, Nat.succ_le_succ le, ?_⟩
    intro b mem
    cases mem with
    | head => exact .head _
    | tail _ h => exact .tail _ (cover b h)

theorem byLength (c : Cache A) (valid : Valid P xs) (short : xs.length ≤ S) :
    ∃ u, Resolve P S c xs u := by
  obtain ⟨ps, le, cover⟩ := coverByLength xs
  exact resolveExists c valid ⟨ps, Nat.le_trans le short, cover⟩

-- Scan for an owner of a slot in the *requested* sequence. The sentinel
-- value 0 for unused slots never needs to be a valid page.
def owner (c : Cache A) (s : Nat) (xs : List Address) :=
  xs.foldr (fun a q => if c.table a.1 = some s then a.1 else q) 0

theorem ownerHit (g : Good P S c) {a : Address} {s : Nat}
    (mem : a ∈ xs) (h : c.table a.1 = some s) : owner c s xs = a.1 := by
  induction xs with
  | nil => exact nomatch mem
  | cons b ys ih =>
    change (if c.table b.1 = some s then b.1 else owner c s ys) = _
    cases decEq (c.table b.1) (some s) with
    | isTrue hb => exact (ite_eq_left hb).trans (g.unique _ _ _ hb h)
    | isFalse ne =>
      cases mem with
      | head => exact False.elim (ne h)
      | tail _ hm => exact (ite_eq_right ne).trans (ih hm)

theorem enumerate (n : Nat) (f : Nat → Nat) :
    ∃ ps : List Nat, ps.length ≤ n ∧ ∀ s, s < n → f s ∈ ps := by
  induction n with
  | zero => exact ⟨[], Nat.le_refl 0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨ps, le, mem⟩ := ih
    refine ⟨f n :: ps, Nat.succ_le_succ le, ?_⟩
    intro s hs
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with
    | inl e => subst s; exact .head _
    | inr lt => exact .tail _ (mem s lt)

theorem necessary (g : Good P S c) (ready : Ready c xs) :
    Valid P xs ∧ Fits S xs := by
  obtain ⟨ps, le, owners⟩ := enumerate S (fun s => owner c s xs)
  constructor
  · intro a mem
    obtain ⟨hi, s, h⟩ := ready a mem
    exact ⟨(g.bounds _ _ h).1, hi⟩
  · refine ⟨ps, le, ?_⟩
    intro a mem
    obtain ⟨_, s, h⟩ := ready a mem
    exact ownerHit g mem h ▸ owners s (g.bounds _ _ h).2

theorem capacityIff (g : Good P S c) (xs : List Address) :
    (∃ u, Resolve P S c xs u) ↔ Valid P xs ∧ Fits S xs := by
  constructor
  · intro run
    obtain ⟨u, r⟩ := run
    obtain ⟨gu, ready, _⟩ := resolved g r
    exact necessary gu ready
  · intro feasible
    exact resolveExists c feasible.1 feasible.2

theorem availableOutput {B D E : Type} {u : Cache A}
    (g : Good P S c) (tr : Trace P S c u) (valid : Valid P xs) (fit : Fits S xs)
    (attention : List A → B) (downstream : D → B → E) (z : D) :
    ∃ v, Resolve P S u xs v ∧
      (gather v xs).map (fun ys => downstream z (attention ys)) =
        some (downstream z (attention (reference u xs))) := by
  obtain ⟨v, r⟩ := resolveExists u valid fit
  exact ⟨v, r, sameOutput g tr r attention downstream z⟩

#print axioms trim
#print axioms spare
#print axioms victim
#print axioms resolveExists
#print axioms coverByLength
#print axioms byLength
#print axioms ownerHit
#print axioms enumerate
#print axioms necessary
#print axioms capacityIff
#print axioms availableOutput
end KVCapacity
