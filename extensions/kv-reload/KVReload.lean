/-!
Single greedy decision at a fixed prefix. Use one common positive denominator
and a common shift for all scores. Roundoff belongs in the bounds. A plan
chooses the pre or post bound for each block on the first n indices.
All bounds refer to logit effects, including interactions along the hybrid
replacement path. No assumption about raw KV norms is sufficient here.
-/
namespace KVReload

def Near (r x y : Nat) := x ≤ y + r ∧ y ≤ x + r

theorem triangle {x y z a b : Nat} (h : Near a x y) (k : Near b y z) :
    Near (a + b) x z := by
  constructor
  · have hz := Nat.le_trans h.1 (Nat.add_le_add_right k.1 a)
    rw [Nat.add_assoc, Nat.add_comm b a] at hz
    exact hz
  · have hx := Nat.le_trans k.2 (Nat.add_le_add_right h.2 b)
    rw [Nat.add_assoc] at hx
    exact hx

def budget (base : Nat) (e : Nat → Nat) : Nat → Nat :=
  Nat.rec base (fun i r => r + e i)

def effect (pre post : Nat → Nat) (reload : Nat → Bool) (i : Nat) :=
  match reload i with
  | true => post i
  | false => pre i

def price (n : Nat) (readCost : Nat → Nat) (reload : Nat → Bool) :=
  budget 0 (effect (fun _ => 0) readCost reload) n

/-- state 0 includes base error. state n is the proposed score. -/
theorem accumulate {base x : Nat} {state e : Nat → Nat}
    (init : Near base x (state 0)) (n : Nat)
    (step : ∀ i, i < n → Near (e i) (state i) (state (i+1))) :
    Near (budget base e n) x (state n) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    exact triangle (ih (fun i hi => step i (Nat.lt_succ_of_lt hi)))
      (step n (Nat.lt_succ_self n))

/-- The source margin is a lower bound on the gap after approximation.
Symmetry of Near also allows swapping the two tables. -/
theorem preserve {w v w' v' r d : Nat} (winner : Near r w w')
    (rival : Near r v v') (gap : v' + d ≤ w') (slack : r + r < d) :
    v < w := by
  have moved := Nat.add_le_add_right rival.1 r
  rw [Nat.add_assoc] at moved
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt moved
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left slack v') (Nat.le_trans gap winner.2)))

variable {P V : Type}

/-- This decision uses the gap observed on the actual recomputed table.
It requires no bound on the gaps of any other plans. -/
theorem recheckedWinner (n base d : Nat) (e : Nat → Nat)
    (exactScore : V → Nat) (state : V → Nat → Nat) (w : V)
    (init : ∀ j, Near base (exactScore j) (state j 0))
    (step : ∀ j i, i < n → Near (e i) (state j i) (state j (i+1)))
    (gap : ∀ j, j ≠ w → state j n + d ≤ state w n)
    (ok : budget base e n + budget base e n < d) :
    ∀ j, j ≠ w → exactScore j < exactScore w := by
  intro j hj
  exact preserve (accumulate (init w) n (step w))
    (accumulate (init j) n (step j)) (gap j hj) ok

-- Use the inductive membership constructors directly.
theorem minimum (r cost : P → Nat) (d : Nat) (plans : List P) :
    (∀ p ∈ plans, ¬ r p + r p < d) ∨
    ∃ p ∈ plans, r p + r p < d ∧
      ∀ q ∈ plans, r q + r q < d → cost p ≤ cost q := by
  induction plans with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons a ps ih =>
    cases Nat.lt_or_ge (r a + r a) d with
    | inl ha =>
      cases ih with
      | inl none =>
        refine .inr ⟨a, .head _, ha, ?_⟩
        intro q mem ok
        cases mem with
        | head => exact Nat.le_refl _
        | tail _ h => exact False.elim (none q h ok)
      | inr some =>
        obtain ⟨p, hp, pass, best⟩ := some
        cases Nat.le_total (cost a) (cost p) with
        | inl le =>
          refine .inr ⟨a, .head _, ha, ?_⟩
          intro q mem ok
          cases mem with
          | head => exact Nat.le_refl _
          | tail _ h => exact Nat.le_trans le (best q h ok)
        | inr le =>
          refine .inr ⟨p, .tail _ hp, pass, ?_⟩
          intro q mem ok
          cases mem with
          | head => exact le
          | tail _ h => exact best q h ok
    | inr fail =>
      cases ih with
      | inl none =>
        apply Or.inl
        intro q mem ok
        cases mem with
        | head => exact Nat.not_lt_of_ge fail ok
        | tail _ h => exact none q h ok
      | inr some =>
        obtain ⟨p, hp, pass, best⟩ := some
        refine .inr ⟨p, .tail _ hp, pass, ?_⟩
        intro q mem ok
        cases mem with
        | head => exact False.elim (Nat.not_lt_of_ge fail ok)
        | tail _ h => exact best q h ok

/-- Costs and minimum are for this list and this certificate alone.
The lower margin d must hold for every eligible recomputed table. -/
theorem certifiedMinimum (plans : List P) (reload : P → Nat → Bool)
    (n base d : Nat) (pre post readCost : Nat → Nat)
    (exactScore : V → Nat) (state : P → V → Nat → Nat) (w : P → V)
    (init : ∀ p ∈ plans, ∀ j, Near base (exactScore j) (state p j 0))
    (step : ∀ p ∈ plans, ∀ j i, i < n →
      Near (effect pre post (reload p) i) (state p j i) (state p j (i+1)))
    (gap : ∀ p ∈ plans, ∀ j, j ≠ w p → state p j n + d ≤ state p (w p) n) :
    let r := fun p => budget base (effect pre post (reload p)) n
    let c := fun p => price n readCost (reload p)
    (∀ p ∈ plans, ¬ r p + r p < d) ∨
    ∃ p ∈ plans, r p + r p < d ∧
      (∀ q ∈ plans, r q + r q < d → c p ≤ c q) ∧
      ∀ j, j ≠ w p → exactScore j < exactScore (w p) := by
  intro r c
  cases minimum r c d plans with
  | inl none => exact .inl none
  | inr some =>
    obtain ⟨p, hp, ok, best⟩ := some
    refine .inr ⟨p, hp, ok, best, ?_⟩
    exact recheckedWinner n base d (effect pre post (reload p)) exactScore
      (state p) (w p) (init p hp) (step p hp) (gap p hp) ok

-- Approximate scores 2 and 0 with radius 1 permit an exact tie.
theorem equalityTie :
    Near 1 1 2 ∧ Near 1 1 0 ∧ 0 + (1+1) = 2 ∧ ¬ (1 : Nat) < 1 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, rfl, Nat.lt_irrefl _⟩

-- Two one-unit changes each pass the single-block test at gap 3.
-- Exact scores (1,2) via (2,1) lead to (3,0), reversing the winner.
theorem separateTestsFail :
    1 + 1 < 3 ∧ Near 1 1 2 ∧ Near 1 2 3 ∧ Near 1 2 1 ∧ Near 1 1 0 ∧
    0 + 3 = 3 ∧ 1 < 2 :=
  ⟨by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, rfl, by decide⟩

-- Exact scores (3,0) and approximate scores (2,0) have the same winner
-- even at the same equality threshold. Failure of the test is inconclusive.
theorem equalityAgreement :
    Near 1 3 2 ∧ Near 1 0 0 ∧ 0 + (1+1) = 2 ∧ 0 < 3 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, rfl, by decide⟩

-- Exact scores (1,2), before (4,0) at radius 3 and after (2,1) at
-- radius 1. The old gap passes the new test, the recomputed winner is wrong.
theorem staleGap :
    Near 3 1 4 ∧ Near 3 2 0 ∧ Near 1 1 2 ∧ Near 1 2 1 ∧
    0 + (1+1) < 4 ∧ 1 + (1+1) ≥ 2 ∧ 1 < 2 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    by decide, by decide, by decide⟩

#print axioms triangle
#print axioms accumulate
#print axioms preserve
#print axioms recheckedWinner
#print axioms minimum
#print axioms certifiedMinimum
#print axioms equalityTie
#print axioms separateTestsFail
#print axioms equalityAgreement
#print axioms staleGap
end KVReload
