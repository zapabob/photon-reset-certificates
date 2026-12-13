import PublishedRows

/- Process the fixed reference rows 0,...,T-1 in right endpoint order.
   cursor t is zero before the first payment, then one past the most
   recent paid index strictly before t. Thus a payment at 0 is visible.
   No monotonicity of the left endpoints is assumed. -/
namespace GreedyPacking
open PublishedRows

def due (u l : Nat) (b : Bool) : Bool := if u ≤ l then b else false

def cursor (left : Nat → Nat) (miss : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => if due (cursor left miss t) (left t) (miss t) then t+1 else cursor left miss t

def schedule (left : Nat → Nat) (miss : Nat → Bool) (t : Nat) : Bool :=
  due (cursor left miss t) (left t) (miss t)

def Earlier (g : Nat → Bool) (a t : Nat) : Prop :=
  ∃ i, a ≤ i ∧ i < t ∧ g i = true

variable (left : Nat → Nat) (miss : Nat → Bool)

theorem cursorStep (t : Nat) :
    cursor left miss (t+1) = if schedule left miss t then t+1 else cursor left miss t := rfl

theorem cursorBound (t : Nat) : cursor left miss t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [cursorStep]
    cases schedule left miss t
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.le_refl _

theorem cursorHit (a t : Nat) :
    a < cursor left miss t ↔ Earlier (schedule left miss) a t := by
  induction t with
  | zero =>
    constructor
    · intro h
      exact False.elim (Nat.not_lt_zero a h)
    · rintro ⟨i, _, hi, _⟩
      exact False.elim (Nat.not_lt_zero i hi)
  | succ t ih =>
    rw [cursorStep]
    cases h : schedule left miss t with
    | false =>
      constructor
      · intro lo
        obtain ⟨i, ai, hi, paid⟩ := ih.mp lo
        exact ⟨i, ai, Nat.lt_trans hi (Nat.lt_succ_self _), paid⟩
      · rintro ⟨i, ai, hi, paid⟩
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl e =>
          subst i
          exact False.elim (Bool.false_ne_true (h.symm.trans paid))
        | inr lt => exact ih.mpr ⟨i, ai, lt, paid⟩
    | true =>
      constructor
      · intro lo
        exact ⟨t, Nat.le_of_lt_succ lo, Nat.lt_succ_self _, h⟩
      · rintro ⟨i, ai, hi, _⟩
        exact Nat.lt_of_le_of_lt ai hi

theorem criterion (t : Nat) :
    schedule left miss t = true ↔
      miss t = true ∧ ¬ Earlier (schedule left miss) (left t) t := by
  have hit := cursorHit left miss (left t) t
  unfold schedule due
  cases Nat.lt_or_ge (left t) (cursor left miss t) with
  | inl lt =>
    rw [ite_eq_right (Nat.not_le_of_lt lt)]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.2 (hit.mp lt))⟩
  | inr ge =>
    rw [ite_eq_left ge]
    exact ⟨fun h => ⟨h, fun e => Nat.not_lt_of_le ge (hit.mpr e)⟩, fun h => h.1⟩

theorem widen {k a b : Nat} (w : Packing left miss k a) (le : a ≤ b) :
    Packing left miss k b := by
  cases w with
  | empty => exact .empty _
  | more lt valid failed prev => exact .more (Nat.lt_of_lt_of_le lt le) valid failed prev

variable {T : Nat}

theorem covers (valid : ∀ t, t < T → miss t = true → left t ≤ t) :
    Covers left miss (schedule left miss) T := by
  intro t lt fail
  cases Nat.lt_or_ge (left t) (cursor left miss t) with
  | inl lo =>
    obtain ⟨i, ai, hi, paid⟩ := (cursorHit left miss _ _).mp lo
    exact ⟨i, ai, Nat.le_of_lt hi, paid⟩
  | inr ge =>
    have no := fun e => Nat.not_lt_of_le ge ((cursorHit left miss _ _).mpr e)
    exact ⟨t, valid t lt fail, Nat.le_refl _, (criterion left miss t).mpr ⟨fail, no⟩⟩

/- Each paid row extends a packing ending strictly before its left endpoint. -/
theorem packingAt (valid : ∀ t, t < T → miss t = true → left t ≤ t) :
    Packing left miss (cost (schedule left miss) T) (cursor left miss T) := by
  induction T with
  | zero => exact .empty _
  | succ t ih =>
    have prev := ih (fun i hi => valid i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    rw [cursorStep]
    change Packing left miss
      (if schedule left miss t then (cost (schedule left miss) t).succ else cost (schedule left miss) t) _
    cases h : schedule left miss t with
    | false => exact prev
    | true =>
      obtain ⟨fail, no⟩ := (criterion left miss t).mp h
      have ge := Nat.le_of_not_lt (fun lt => no ((cursorHit left miss _ _).mp lt))
      exact .more (Nat.lt_succ_self t) (valid t (Nat.lt_succ_self t) fail) fail (widen left miss prev ge)

theorem packing (valid : ∀ t, t < T → miss t = true → left t ≤ t) :
    Packing left miss (cost (schedule left miss) T) T :=
  widen left miss (packingAt left miss valid) (cursorBound left miss T)

theorem minimal (valid : ∀ t, t < T → miss t = true → left t ≤ t)
    (p : Nat → Bool) (ok : Covers left miss p T) :
    cost (schedule left miss) T ≤ cost p T :=
  PublishedRows.lower (packing left miss valid) ok

theorem realize (valid : ∀ t, t < T → miss t = true → left t ≤ t) :
    ∃ g, (∀ t, g t = true ↔ miss t = true ∧ ¬ Earlier g (left t) t) ∧
      Covers left miss g T ∧ Packing left miss (cost g T) T ∧
      ∀ p, Covers left miss p T → cost g T ≤ cost p T :=
  ⟨schedule left miss, criterion left miss, covers left miss valid,
    packing left miss valid, minimal left miss valid⟩

end GreedyPacking
#print axioms GreedyPacking.cursorStep
#print axioms GreedyPacking.cursorBound
#print axioms GreedyPacking.cursorHit
#print axioms GreedyPacking.criterion
#print axioms GreedyPacking.widen
#print axioms GreedyPacking.covers
#print axioms GreedyPacking.packingAt
#print axioms GreedyPacking.packing
#print axioms GreedyPacking.minimal
#print axioms GreedyPacking.realize
