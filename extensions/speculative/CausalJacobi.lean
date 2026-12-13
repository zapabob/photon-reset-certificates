/-!
Jacobi updates of token IDs for a fixed history and deterministic tie rule.
One round reads the previous stream throughout. Only coordinates i < K are
constrained. A row i may read candidate IDs strictly before i. Results are
pointwise on prefixes, with no equality of functions inferred from them.

This is a bound on rounds for a fixed mathematical map. The correspondence
between that map and an implementation, including cache state, masks,
numerical kernels and tie handling, is a separate premise. The result does
not estimate latency, acceptance probabilities or a reset cost.
-/
namespace CausalJacobi

abbrev Stream := Nat → Nat
abbrev Rule := Stream → Stream

def Same (k : Nat) (x y : Stream) : Prop :=
  ∀ i, i < k → x i = y i

def Strict (T : Rule) (K : Nat) : Prop :=
  ∀ x y i, i < K → Same i x y → T x i = T y i

def Fixed (T : Rule) (k : Nat) (x : Stream) : Prop :=
  Same k (T x) x

def iterate (T : Rule) : Nat → Stream → Stream
  | 0, x => x
  | n + 1, x => T (iterate T n x)

variable {T : Rule} {K n r : Nat} {x y : Stream}

theorem restrict (h : Strict T K) (le : r ≤ K) : Strict T r :=
  fun a b i hi => h a b i (Nat.lt_of_lt_of_le hi le)

-- One pass extends agreement by one coordinate, including the last one
-- for which strict causality is known.
theorem extend (h : Strict T K) (lt : n < K) (p : Same n x y) :
    Same (n + 1) (T x) (T y) := by
  intro i hi
  exact h x y i (Nat.lt_of_lt_of_le hi lt)
    (fun j hj => p j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))

theorem common (h : Strict T K) (le : n ≤ K) (x y : Stream) :
    Same n (iterate T n x) (iterate T n y) := by
  induction n with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    exact extend (T := T) (x := iterate T n x) (y := iterate T n y)
      h le (ih (Nat.le_of_lt le))

-- This equality follows from composition by induction, without funext.
theorem commute (T : Rule) (n : Nat) (x : Stream) :
    iterate T n (T x) = T (iterate T n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T ih

theorem fixedAfter (h : Strict T K) (seed : Stream) :
    Fixed T K (iterate T K seed) := by
  intro i hi
  exact (congrArg (fun z : Stream => z i) (commute T K seed).symm).trans
    (common h (Nat.le_refl K) (T seed) seed i hi)

theorem stable (h : Strict T K) (f : Fixed T K x) (n : Nat) :
    Same K (iterate T n x) x := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    exact (h (iterate T n x) x i hi (fun j hj => ih j (Nat.lt_trans hj hi))).trans (f i hi)

theorem unique (h : Strict T K) (fx : Fixed T K x) (fy : Fixed T K y) :
    Same K x y := by
  intro i hi
  exact (stable h fx K i hi).symm.trans
    ((common h (Nat.le_refl K) x y i hi).trans (stable h fy K i hi))

-- An accepted prefix is correct exactly when every row in that prefix
-- is already fixed under this same strictly causal target map.
theorem prefixCriterion (h : Strict T K) (le : r ≤ K) (seed z : Stream) :
    Fixed T r z ↔ Same r z (iterate T K seed) := by
  have fix := fixedAfter h seed
  constructor
  · exact fun good => unique (restrict h le) good
      (fun i hi => fix i (Nat.lt_of_lt_of_le hi le))
  · intro agree i hi
    have bound := Nat.lt_of_lt_of_le hi le
    exact (h z (iterate T K seed) i bound (fun j hj => agree j (Nat.lt_trans hj hi))).trans
      ((fix i bound).trans (agree i hi).symm)

theorem convergence (h : Strict T K) (seed : Stream) :
    let point := iterate T K seed
    Fixed T K point ∧ (∀ z, Same K point (iterate T K z)) ∧
      (∀ z, Fixed T K z → Same K point z) :=
  ⟨fixedAfter h seed, common h (Nat.le_refl K) seed,
   fun _ f => unique h (fixedAfter h seed) f⟩

def shift (z : Stream) : Stream
  | 0 => 1
  | i + 1 => z i

def zeros : Stream := fun _ => 0

theorem shiftStrict (K : Nat) : Strict shift K := by
  intro a b i _ p
  cases i with
  | zero => rfl
  | succ i => exact p i (Nat.lt_succ_self i)

theorem frontier (n : Nat) :
    iterate shift n zeros n = 0 ∧ shift (iterate shift n zeros) n = 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih

-- The next coordinate still changes after each n < K rounds. Two seeds
-- disagree there, so no uniformly smaller number of passes suffices.
theorem tight (lt : n < K) :
    ¬ Fixed shift K (iterate shift n zeros) ∧
    ¬ Same K (iterate shift n zeros) (iterate shift n (shift zeros)) := by
  have e := frontier n
  have diff : shift (iterate shift n zeros) n ≠ iterate shift n zeros n :=
    fun eq => Nat.noConfusion (e.2.symm.trans (eq.trans e.1))
  exact ⟨fun f => diff (f n lt),
    fun p => diff ((congrArg (fun z : Stream => z n) (commute shift n zeros).symm).trans
      (p n lt).symm)⟩

theorem localOnly :
    let z := iterate shift 1 zeros
    Strict shift 2 ∧ Fixed shift 1 z ∧ ¬ Fixed shift 2 z ∧
      z 0 = 1 ∧ z 1 = 0 ∧ shift z 1 = 1 :=
  ⟨shiftStrict 2, fixedAfter (shiftStrict 1) zeros,
   (tight (Nat.lt_succ_self 1)).1, rfl, rfl, rfl⟩

-- A no-future mask that permits reading the candidate at i is weaker.
def Masked (T : Rule) (K : Nat) : Prop :=
  ∀ a b i, i < K → Same (i + 1) a b → T a i = T b i

theorem diagonalCounterexample :
    let T : Rule := fun z => z
    Masked T 1 ∧ ¬ Strict T 1 ∧ Fixed T 1 zeros ∧ Fixed T 1 (shift zeros) ∧
      ¬ Same 1 zeros (shift zeros) := by
  have diff : zeros 0 ≠ shift zeros 0 := fun e => Nat.noConfusion e
  have empty : Same 0 zeros (shift zeros) := fun i hi => False.elim (Nat.not_lt_zero i hi)
  exact ⟨fun _ _ i _ p => p i (Nat.lt_succ_self i),
    fun h => diff (h zeros (shift zeros) 0 (Nat.lt_succ_self 0) empty),
    fun _ _ => rfl, fun _ _ => rfl, fun p => diff (p 0 (Nat.lt_succ_self 0))⟩

end CausalJacobi

#print axioms CausalJacobi.restrict
#print axioms CausalJacobi.extend
#print axioms CausalJacobi.common
#print axioms CausalJacobi.commute
#print axioms CausalJacobi.fixedAfter
#print axioms CausalJacobi.stable
#print axioms CausalJacobi.unique
#print axioms CausalJacobi.prefixCriterion
#print axioms CausalJacobi.convergence
#print axioms CausalJacobi.shiftStrict
#print axioms CausalJacobi.frontier
#print axioms CausalJacobi.tight
#print axioms CausalJacobi.localOnly
#print axioms CausalJacobi.diagonalCounterexample
