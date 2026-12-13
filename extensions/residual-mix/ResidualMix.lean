/- Exact four-stream mixing before an additive write. All output numerators
   use denominator 1024. Common offsets permit signed input coordinates. -/
namespace ResidualMix

set_option maxRecDepth 4096

inductive Lane where
  | a | b | c | d
open Lane

def total (x : Lane → Nat) : Nat := (x a + x b) + (x c + x d)

def pick (w x y z : Nat) : Lane → Nat
  | a => w
  | b => x
  | c => y
  | d => z

def bonus : Lane → Lane → Nat
  | a => pick 1020 0 0 0
  | b => pick 0 1020 0 0
  | c => pick 0 0 1020 0
  | d => pick 0 0 0 1020

def entry (i j : Lane) : Nat := bonus i j + 1
def mix (x : Lane → Nat) (i : Lane) : Nat := x i * 1020 + total x
def put (x u : Lane → Nat) (i : Lane) : Nat := mix x i + u i * 1024

theorem positive (i j : Lane) : 0 < entry i j := Nat.zero_lt_succ _
theorem diagonal (i : Lane) : entry i i = 1021 := by cases i <;> rfl
theorem offDiagonal (i j : Lane) (ne : i ≠ j) : entry i j = 1 := by
  cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)

theorem rowSum (i : Lane) : total (entry i) = 1024 := by cases i <;> rfl
theorem columnSum (j : Lane) : total (fun i => entry i j) = 1024 := by cases j <;> rfl

theorem doubleStochastic :
    (∀ i j, 0 ≤ entry i j) ∧ (∀ i, total (entry i) = 1024) ∧
    (∀ j, total (fun i => entry i j) = 1024) :=
  ⟨fun i j => Nat.le_of_lt (positive i j), rowSum, columnSum⟩

theorem shuffle (w x y z : Nat) : (w + x) + (y + z) = (w + y) + (x + z) :=
  Nat.add_add_add_comm _ _ _ _

theorem timesAdd (x y z : Nat) : (x + y) * z = x * z + y * z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
    exact shuffle _ _ _ _

theorem timesPlus (x y z : Nat) : x * (y + z) = x * y + x * z := by
  rw [Nat.mul_comm x (y + z), timesAdd, Nat.mul_comm y x, Nat.mul_comm z x]

theorem timesAssoc (x y z : Nat) : (x * y) * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ih, timesPlus]

theorem totalCongr (x y : Lane → Nat) (eq : ∀ i, x i = y i) : total x = total y := by
  unfold total
  rw [eq a, eq b, eq c, eq d]

theorem totalPlus (x y : Lane → Nat) : total (fun i => x i + y i) = total x + total y := by
  unfold total
  rw [shuffle (x a), shuffle (x c)]
  exact shuffle _ _ _ _

theorem totalScale (x : Lane → Nat) (k : Nat) : total (fun i => x i * k) = total x * k := by
  unfold total
  rw [timesAdd (x a + x b), timesAdd (x a), timesAdd (x c)]

theorem totalConst (q : Nat) : total (fun _ => q) = q * 4 := by
  have two : q * 2 = q + q := by rw [Nat.mul_succ, Nat.mul_one]
  exact (congrArg (fun z => z + z) two.symm).trans (timesPlus q 2 2).symm

theorem spike (x : Lane → Nat) (i : Lane) :
    total (fun j => x j * bonus i j) = x i * 1020 := by
  cases i with
  | a => rfl
  | b => exact Nat.zero_add _
  | c => exact Nat.zero_add _
  | d =>
    change 0 + (0 + x d * 1020) = _
    rw [Nat.zero_add, Nat.zero_add]

theorem matrixRow (x : Lane → Nat) (i : Lane) :
    total (fun j => x j * entry i j) = mix x i := by
  have e (j : Lane) : x j * entry i j = x j * bonus i j + x j := Nat.mul_succ _ _
  rw [totalCongr _ _ e, totalPlus (fun j => x j * bonus i j) x, spike]
  rfl

theorem preserves (x : Lane → Nat) : total (mix x) = total x * 1024 := by
  change total (fun i => x i * 1020 + total x) = _
  rw [totalPlus (fun i => x i * 1020) (fun _ => total x), totalScale, totalConst]
  exact (timesPlus _ 1020 4).symm

theorem consensus (q : Nat) (i : Lane) : mix (fun _ => q) i = q * 1024 := by
  unfold mix
  rw [totalConst]
  exact (timesPlus _ 1020 4).symm

theorem translate (x : Lane → Nat) (q : Nat) (i : Lane) :
    mix (fun j => x j + q) i = mix x i + q * 1024 := by
  unfold mix
  rw [timesAdd, totalPlus x (fun _ => q), totalConst, shuffle]
  rw [← timesPlus q 1020 4]

theorem monotone (x y : Lane → Nat) (le : ∀ i, x i ≤ y i) (i : Lane) :
    mix x i ≤ mix y i :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (le i))
    (Nat.add_le_add (Nat.add_le_add (le a) (le b)) (Nat.add_le_add (le c) (le d)))

theorem inRange (x : Lane → Nat) (lo hi : Nat) (h : ∀ j, lo ≤ x j ∧ x j ≤ hi) (i : Lane) :
    lo * 1024 ≤ mix x i ∧ mix x i ≤ hi * 1024 := by
  rw [← consensus lo i, ← consensus hi i]
  exact ⟨monotone _ _ (fun j => (h j).1) i, monotone _ _ (fun j => (h j).2) i⟩

theorem ratio (v : Nat) : v * 1020 * 256 = v * 255 * 1024 := by
  have split : v * 1020 = v * 255 * 4 := (timesAssoc v 255 4).symm
  rw [split, timesAssoc (v * 255) 4 256]

/-- Cross-add the two coordinates instead of truncating a signed subtraction. -/
theorem difference (x : Lane → Nat) (i j : Lane) :
    mix x i * 256 + x j * 255 * 1024 = mix x j * 256 + x i * 255 * 1024 := by
  unfold mix
  rw [timesAdd, timesAdd (x j * 1020), ratio, ratio]
  rw [Nat.add_right_comm (x i * 255 * 1024), Nat.add_right_comm (x j * 255 * 1024),
    Nat.add_comm (x i * 255 * 1024)]

theorem contraction (x : Lane → Nat) (i j : Lane) (g : Nat) (gap : x i = x j + g) :
    mix x i * 256 = mix x j * 256 + g * 255 * 1024 := by
  unfold mix
  rw [gap, timesAdd (x j) g, Nat.add_right_comm, timesAdd, ratio g]

theorem span (x : Lane → Nat) (i j : Lane) (g : Nat)
    (ends : ∀ l, x j ≤ x l ∧ x l ≤ x i) (gap : x i = x j + g) :
    (∀ l, mix x j ≤ mix x l ∧ mix x l ≤ mix x i) ∧
      mix x i * 256 = mix x j * 256 + g * 255 * 1024 := by
  refine ⟨?_, contraction x i j g gap⟩
  intro l
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (ends l).1) (Nat.le_refl _),
    Nat.add_le_add (Nat.mul_le_mul_right _ (ends l).2) (Nat.le_refl _)⟩

/-- The additive write is applied after the four-stream mixer. -/
theorem putTotal (x u : Lane → Nat) :
    total (put x u) = (total x + total u) * 1024 := by
  change total (fun i => mix x i + u i * 1024) = _
  rw [totalPlus (mix x) (fun i => u i * 1024), preserves, totalScale, timesAdd]

theorem putTranslate (x u : Lane → Nat) (q r : Nat) (i : Lane) :
    put (fun j => x j + q) (fun j => u j + r) i = put x u i + (q + r) * 1024 := by
  unfold put
  rw [translate, timesAdd, timesAdd q, shuffle]

theorem putBound (x u : Lane → Nat) (i j : Lane) (g h : Nat)
    (xle : x i ≤ x j + g) (ule : u i ≤ u j + h) :
    put x u i ≤ put x u j + (g * 1020 + h * 1024) := by
  have lx := Nat.add_le_add (Nat.mul_le_mul_right 1020 xle) (Nat.le_refl (total x))
  rw [timesAdd, Nat.add_right_comm] at lx
  have lu := Nat.mul_le_mul_right 1024 ule
  rw [timesAdd] at lu
  unfold put mix
  rw [shuffle (x j * 1020 + total x)]
  exact Nat.add_le_add lx lu

/-- An unequal injection creates disagreement from a zero input. -/
theorem injectionBreak :
    put (fun _ => 0) (pick 1 0 0 0) a = 1024 ∧
    put (fun _ => 0) (pick 1 0 0 0) b = 0 := by
  constructor <;> rfl

def Trajectory (x u : Nat → Lane → Nat) : Prop :=
  ∀ t i, x (t + 1) i * 1024 = put (x t) (u t) i

theorem unitTrajectory : Trajectory (fun t _ => t) (fun _ _ => 1) := by
  intro t i
  change (t + 1) * 1024 = mix (fun _ => t) i + 1 * 1024
  rw [timesAdd, consensus]

theorem unboundedConsensus :
    ∃ x u : Nat → Lane → Nat, Trajectory x u ∧ (∀ i, x 0 i = 0) ∧
      (∀ t i, u t i = 1) ∧ (∀ t i j, x t i = x t j) ∧
      (∀ limit, ∃ t, ∀ i, limit < x t i) := by
  exact ⟨fun t _ => t, fun _ _ => 1, unitTrajectory, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun limit => ⟨limit + 1, fun _ => Nat.lt_succ_self _⟩⟩

/-- Locality concerns input dependence, not numerical agreement. -/
def InCone (cone : Nat → Nat → Prop)
    (f : (Nat → Lane → Nat) → Nat → Lane → Nat) : Prop :=
  ∀ x y t, (∀ s, cone t s → ∀ i, x s i = y s i) → ∀ i, f x t i = f y t i

def update (inject : (Nat → Lane → Nat) → Nat → Lane → Nat)
    (x : Nat → Lane → Nat) (t : Nat) (i : Lane) : Nat :=
  put (x t) (inject x t) i

theorem coneLocal (cone : Nat → Nat → Prop) (inject : (Nat → Lane → Nat) → Nat → Lane → Nat)
    (self : ∀ t, cone t t) (inside : InCone cone inject) : InCone cone (update inject) := by
  intro x y t agree i
  have eq := agree t (self t)
  unfold update put mix
  rw [eq i, totalCongr _ _ eq, inside x y t agree i]

end ResidualMix

#print axioms ResidualMix.positive
#print axioms ResidualMix.diagonal
#print axioms ResidualMix.offDiagonal
#print axioms ResidualMix.rowSum
#print axioms ResidualMix.columnSum
#print axioms ResidualMix.doubleStochastic
#print axioms ResidualMix.shuffle
#print axioms ResidualMix.timesAdd
#print axioms ResidualMix.timesPlus
#print axioms ResidualMix.timesAssoc
#print axioms ResidualMix.totalCongr
#print axioms ResidualMix.totalPlus
#print axioms ResidualMix.totalScale
#print axioms ResidualMix.totalConst
#print axioms ResidualMix.spike
#print axioms ResidualMix.matrixRow
#print axioms ResidualMix.preserves
#print axioms ResidualMix.consensus
#print axioms ResidualMix.translate
#print axioms ResidualMix.monotone
#print axioms ResidualMix.inRange
#print axioms ResidualMix.ratio
#print axioms ResidualMix.difference
#print axioms ResidualMix.contraction
#print axioms ResidualMix.span
#print axioms ResidualMix.putTotal
#print axioms ResidualMix.putTranslate
#print axioms ResidualMix.putBound
#print axioms ResidualMix.injectionBreak
#print axioms ResidualMix.unitTrajectory
#print axioms ResidualMix.unboundedConsensus
#print axioms ResidualMix.coneLocal
