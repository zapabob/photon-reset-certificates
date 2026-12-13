/- Words include every component of both K and V and the scale seen
   when decoding a cell. Side state is a snapshot at the committed cut. -/
namespace PrefixKV

def Row := Nat → Nat → Nat
structure Cache where
  live : Nat
  word : Nat → Row
  side : Nat → Nat

def Same (s t : Cache) : Prop :=
  s.live = t.live ∧ (∀ i, i < s.live → ∀ h d, s.word i h d = t.word i h d) ∧
    (∀ k, s.side k = t.side k)

def push (s : Cache) (x : Row) : Cache :=
  ⟨s.live.succ, fun i => if i = s.live then x else s.word i, s.side⟩

def write (s : Cache) : List Row → Cache
  | [] => s
  | x :: xs => write (push s x) xs

def rollback (scratch : Cache) (n : Nat) (snapshot : Nat → Nat) : Cache :=
  ⟨n, scratch.word, snapshot⟩

def observe (s : Cache) (i h d : Nat) : Option Nat :=
  if i < s.live then some (s.word i h d) else none

theorem length (s : Cache) (xs : List Row) : (write s xs).live = s.live + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (push s x)).trans (Nat.succ_add _ _)

theorem split (s : Cache) (xs ys : List Row) :
    write s (xs ++ ys) = write (write s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (push s x)

theorem earlier (s : Cache) (x : Row) (i : Nat) (hi : i < s.live) :
    (push s x).word i = s.word i := ite_eq_right (Nat.ne_of_lt hi)

theorem prefixWords (s : Cache) (xs : List Row) (i : Nat) (hi : i < s.live) :
    (write s xs).word i = s.word i := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (push s x) (Nat.lt_succ_of_lt hi)).trans (earlier s x i hi)

theorem restore (s : Cache) (kept bad : List Row) (saved : Nat → Nat)
    (hs : ∀ k, saved k = (write s kept).side k) :
    Same (rollback (write s (kept ++ bad)) (s.live + kept.length) saved) (write s kept) := by
  refine ⟨(length s kept).symm, ?_, hs⟩
  intro i hi h d
  have lt : i < (write s kept).live := (length s kept).symm ▸ (show i < s.live + kept.length from hi)
  exact congrArg (fun b : Cache => b.word i h d) (split s kept bad) |>.trans
    (congrArg (fun r : Row => r h d) (prefixWords (write s kept) bad i lt))

theorem readSame (s t : Cache) (ht : Same s t) (i h d : Nat) :
    observe s i h d = observe t i h d := by
  unfold observe
  by_cases a : i < s.live
  · have b : i < t.live := ht.1 ▸ a
    exact (ite_eq_left a).trans ((congrArg some (ht.2.1 i a h d)).trans (ite_eq_left b).symm)
  · have b : ¬ i < t.live := ht.1 ▸ a
    exact (ite_eq_right a).trans (ite_eq_right b).symm

/- Arbitrary pure folds model attention, copying and scale estimation
   over a list of addresses, with invalid reads represented by none. -/
def scan {α : Type} (f : α → Option Nat → α) (s : Cache) (a : α) :
    List (Nat × Nat × Nat) → α
  | [] => a
  | (i,h,d) :: xs => scan f s (f a (observe s i h d)) xs

theorem noninterference {α : Type} (f : α → Option Nat → α) (s t : Cache)
    (ht : Same s t) (a : α) (xs : List (Nat × Nat × Nat)) :
    scan f s a xs = scan f t a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons addr xs ih =>
    obtain ⟨i,h,d⟩ := addr
    exact (ih (f a (observe s i h d))).trans
      (congrArg (fun u => scan f t (f a u) xs) (readSame s t ht i h d))

def page (n scale : Nat) : Cache :=
  ⟨n, fun _ _ d => if d = 0 then 1 else scale, fun _ => 0⟩

def decode (s : Cache) : Nat := s.word 0 0 0 * s.word 0 0 1

theorem pointerOnly :
    let good := page 1 1
    let bad := rollback (page 2 100) 1 good.side
    bad.live = good.live ∧ bad.word 0 0 0 = good.word 0 0 0 ∧
      decode bad ≠ decode good ∧ ¬ Same bad good := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    exact Nat.noConfusion (show 99 = 0 from Nat.succ.inj h)
  · intro h
    exact Nat.noConfusion (show 99 = 0 from Nat.succ.inj (h.2.1 0 (Nat.zero_lt_succ 0) 0 1))

end PrefixKV
#print axioms PrefixKV.length
#print axioms PrefixKV.split
#print axioms PrefixKV.earlier
#print axioms PrefixKV.prefixWords
#print axioms PrefixKV.restore
#print axioms PrefixKV.readSame
#print axioms PrefixKV.noninterference
#print axioms PrefixKV.pointerOnly
