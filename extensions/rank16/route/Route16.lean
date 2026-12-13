/- Route stability after a single rank-16 mute.
   Scores are natural numerators in common units, with a common offset
   per comparison if needed.  No division, real arithmetic or rounding
   implementation is used.  Strict separation is required only across
   the selected/unselected boundary. -/
namespace Route16

theorem regroup (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c+d), Nat.add_assoc a c (b+d),
      ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d]

/-- Primitive recursion avoids the propositional extensionality used in
    the library's distributive-law proof in Lean 4.36.0. -/
theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [ih, regroup]

/-- A concrete way to certify the first error. hi and lo name the
    larger and smaller codes at a worst coordinate. The balance is the
    signed deleted term, split into nonnegative adverse and favourable
    parts, plus two nonnegative rounding residuals, after clearing D. -/
theorem deletionBound {D e s q B delta hi lo u v re rf : Nat}
    (dist : hi = lo + e)
    (balance : D * hi + s * (q * v) + rf = D * lo + s * (q * u) + re)
    (amplitude : u ≤ B) (residual : re ≤ D * delta) :
    D * e ≤ s * (q * B) + D * delta := by
  have bound : D * hi ≤ D * lo + (s * (q * B) + D * delta) := by
    calc
      D * hi ≤ D * hi + s * (q * v) + rf :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      _ = D * lo + s * (q * u) + re := balance
      _ ≤ D * lo + (s * (q * B) + D * delta) := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left
          (Nat.add_le_add (Nat.mul_le_mul_left s (Nat.mul_le_mul_left q amplitude)) residual) _
  rw [dist, Nat.mul_add] at bound
  exact Nat.le_of_not_gt (fun gt =>
    Nat.not_lt_of_ge bound (Nat.add_lt_add_left gt (D * lo)))

/-- The initial error and seed are in the same units. D is the fixed
    positive denominator. The two inequalities are supplied certificates. -/
theorem seedBound {D e s q B delta seed : Nat} (pos : 0 < D)
    (drop : D * e ≤ s * (q * B) + D * delta)
    (cap : s * (q * B) + D * delta ≤ D * seed) : e ≤ seed := by
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans drop cap) pos

theorem pair {a b a' b' E : Nat}
    (margin : b + 2 * E < a) (fall : a ≤ a' + E) (rise : b' ≤ b + E) :
    b' < a' := by
  rw [Nat.two_mul, ← Nat.add_assoc] at margin
  have shifted : b' + E < a' + E :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right rise E) (Nat.lt_of_lt_of_le margin fall)
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_lt_of_ge (Nat.add_le_add_right bad E) shifted

def Moves (n : Nat) (x y : Nat → Nat) (E : Nat) : Prop :=
  ∀ i, i < n → x i ≤ y i + E ∧ y i ≤ x i + E

def Gap (n : Nat) (a : Nat → Bool) (x : Nat → Nat) (E : Nat) : Prop :=
  ∀ i j, i < n → j < n → a i = true → a j = false → x j + 2 * E < x i

def Ahead (n : Nat) (a : Nat → Bool) (y : Nat → Nat) : Prop :=
  ∀ i j, i < n → j < n → a i = true → a j = false → y j < y i

def WeakTop (n : Nat) (b : Nat → Bool) (y : Nat → Nat) : Prop :=
  ∀ i j, i < n → j < n → b i = true → b j = false → y j ≤ y i

theorem inflate {n E F : Nat} {x y : Nat → Nat}
    (moves : Moves n x y E) (le : E ≤ F) : Moves n x y F :=
  fun i hi => ⟨Nat.le_trans (moves i hi).1 (Nat.add_le_add_left le (y i)),
    Nat.le_trans (moves i hi).2 (Nat.add_le_add_left le (x i))⟩

theorem allPairs {n E : Nat} {a : Nat → Bool} {x y : Nat → Nat}
    (margin : Gap n a x E) (moves : Moves n x y E) : Ahead n a y :=
  fun i j hi hj ai aj =>
    pair (margin i j hi hj ai aj) (moves i hi).1 (moves j hj).2

/- Exact finite membership, including ties inside either group. -/
def bit : Bool → Nat
  | false => 0
  | true => 1

def size (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => size a n + bit (a n)

/-- The value of the maximum k-subset sum can be stable even when
    its maximizing IDs change. A maximizing set is supplied as a witness. -/
def subtotal (a : Nat → Bool) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => subtotal a x n + bit (a n) * x n

def TopSum (n k : Nat) (x : Nat → Nat) (u : Nat) : Prop :=
  (∃ a, size a n = k ∧ subtotal a x n = u) ∧
  (∀ a, size a n = k → subtotal a x n ≤ u)

theorem subtotalBound (a : Nat → Bool) (x y : Nat → Nat) (E n : Nat) :
    (∀ i, i < n → x i ≤ y i + E) → subtotal a x n ≤ subtotal a y n + size a n * E := by
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro m
    change subtotal a x n + bit (a n) * x n ≤
      (subtotal a y n + bit (a n) * y n) + (size a n + bit (a n)) * E
    rw [addMul, regroup, ← Nat.mul_add (bit (a n)) (y n) E]
    exact Nat.add_le_add (ih (fun i hi => m i (Nat.lt_succ_of_lt hi)))
      (Nat.mul_le_mul_left (bit (a n)) (m n (Nat.lt_succ_self n)))

theorem maxDrift {n k E u v : Nat} {x y : Nat → Nat} (m : Moves n x y E)
    (hx : TopSum n k x u) (hy : TopSum n k y v) :
    u ≤ v + k * E ∧ v ≤ u + k * E := by
  constructor
  · cases hx.1 with
    | intro a ha =>
      have b := subtotalBound a x y E n (fun i hi => (m i hi).1)
      rw [ha.2, ha.1] at b
      exact Nat.le_trans b (Nat.add_le_add_right (hy.2 a ha.1) _)
  · cases hy.1 with
    | intro a ha =>
      have b := subtotalBound a y x E n (fun i hi => (m i hi).2)
      rw [ha.2, ha.1] at b
      exact Nat.le_trans b (Nat.add_le_add_right (hx.2 a ha.1) _)

def Same (n : Nat) (a b : Nat → Bool) : Prop :=
  ∀ i, i < n → a i = b i

def NoCross (n : Nat) (a b : Nat → Bool) : Prop :=
  ∀ i j, i < n → j < n → a i = true → b i = false →
    a j = false → b j = true → False

theorem bitMono {a b : Bool} (h : a = true → b = true) : bit a ≤ bit b := by
  cases a with
  | false => exact Nat.zero_le _
  | true =>
    rw [h rfl]
    exact Nat.le_refl _

theorem sizeMono {a b : Nat → Bool} (n : Nat) :
    (∀ i, i < n → a i = true → b i = true) → size a n ≤ size b n := by
  induction n with
  | zero => intro _; exact Nat.le_refl _
  | succ n ih =>
    intro h
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (bitMono (h n (Nat.lt_succ_self n)))

theorem noLastLoss {n : Nat} {a b : Nat → Bool}
    (equal : size a (n+1) = size b (n+1)) (ex : NoCross (n+1) a b)
    (ha : a n = true) (hb : b n = false) : False := by
  have sub : size b n ≤ size a n := by
    apply sizeMono
    intro j hj bj
    cases aj : a j with
    | true => rfl
    | false =>
      exact False.elim (ex n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj) ha hb aj bj)
  rw [size, size, ha, hb] at equal
  have lt : size a n < size b n := Nat.le_of_eq equal
  exact Nat.not_lt_of_ge sub lt

theorem equalMask {a b : Nat → Bool} (n : Nat) :
    size a n = size b n → NoCross n a b → Same n a b := by
  induction n with
  | zero =>
    intro _ _ i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    intro equal ex
    have rev : NoCross (n+1) b a :=
      fun i j hi hj bi ai bj aj => ex j i hj hi aj bj ai bi
    have last : a n = b n := by
      cases ha : a n <;> cases hb : b n
      · rfl
      · exact False.elim (noLastLoss equal.symm rev hb ha)
      · exact False.elim (noLastLoss equal ex ha hb)
      · rfl
    rw [size, size, last] at equal
    have eqSize : size a n = size b n := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge (Nat.le_of_eq equal)
          (Nat.add_lt_add_right gt (bit (b n))))
      · exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge (Nat.le_of_eq equal.symm)
          (Nat.add_lt_add_right gt (bit (b n))))
    have shorter : Same n a b :=
      ih eqSize
        (fun i j hi hj => ex i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl h => exact shorter i h
    | inr h => rw [h]; exact last

/-- Only the size and weak ranking of the changed selector are assumed.
    The match of its selected indices is a conclusion. -/
theorem selected {n E : Nat} {a b : Nat → Bool} {x y : Nat → Nat}
    (equal : size a n = size b n) (weak : WeakTop n b y)
    (margin : Gap n a x E) (moves : Moves n x y E) : Same n a b := by
  apply equalMask n equal
  intro i j hi hj ai bi aj bj
  exact Nat.not_lt_of_ge (weak j i hj hi bj bi) (allPairs margin moves i j hi hj ai aj)

/-- A rank is isolated by two adjacent stable top-k masks for the same
    scorer. Top-16 membership alone cannot identify the last expert. -/
theorem slotStable {n : Nat} {a b c d : Nat → Bool}
    (outer : Same n a b) (inner : Same n c d) :
    ∀ i, i < n → (a i = true ∧ c i = false ↔ b i = true ∧ d i = false) := by
  intro i hi
  rw [outer i hi, inner i hi]

structure Stage where
  width : Nat
  base : Nat → Nat
  changed : Nat → Nat
  oldMask : Nat → Bool
  newMask : Nat → Bool
  gain : Nat
  rounding : Nat

def err (d : Stage) (r : Nat) : Nat := d.gain * r + d.rounding

def Valid (d : Stage) (e : Nat) : Prop :=
  size d.oldMask d.width = size d.newMask d.width ∧
  WeakTop d.width d.newMask d.changed ∧
  Moves d.width d.base d.changed (err d e)

def Guard (d : Stage) (r : Nat) : Prop := Gap d.width d.oldMask d.base (err d r)
def Fixed (d : Stage) : Prop := Same d.width d.oldMask d.newMask

theorem movesBound {d : Stage} {e r : Nat} (le : e ≤ r)
    (moves : Moves d.width d.base d.changed (err d e)) :
    Moves d.width d.base d.changed (err d r) :=
  inflate moves (Nat.add_le_add_right (Nat.mul_le_mul_left d.gain le) d.rounding)

theorem stageFixed {d : Stage} {e r : Nat} (le : e ≤ r)
    (v : Valid d e) (g : Guard d r) : Fixed d :=
  selected v.1 v.2.1 g (movesBound (d := d) le v.2.2)

structure Trace where
  error : Nat → Nat
  seed : Nat
  L : Nat → Nat
  tau : Nat → Nat
  route : Nat → Stage

def radius (p : Trace) : Nat → Nat
  | 0 => p.seed
  | t + 1 => p.L t * radius p t + p.tau t

/-- At index t the score bounds do not presume Fixed (p.route t).
    Only the transition to t+1 is allowed to require that fact. -/
structure Conditions (p : Trace) (T : Nat) : Prop where
  valid : ∀ t, t < T → Valid (p.route t) (p.error t)
  guard : ∀ t, t < T → Guard (p.route t) (radius p t)
  update : ∀ t, t < T → Fixed (p.route t) →
    p.error (t+1) ≤ p.L t * p.error t + p.tau t

theorem prefixBound {p : Trace} {T : Nat}
    (initial : p.error 0 ≤ p.seed) (h : Conditions p T) :
    ∀ t, t ≤ T → p.error t ≤ radius p t := by
  intro t
  induction t with
  | zero => intro _; exact initial
  | succ t ih =>
    intro ht
    have bound := ih (Nat.le_of_succ_le ht)
    have same := stageFixed bound (h.valid t ht) (h.guard t ht)
    exact Nat.le_trans (h.update t ht same)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (p.L t) bound) (p.tau t))

theorem allRoutes {p : Trace} {T : Nat}
    (initial : p.error 0 ≤ p.seed) (h : Conditions p T) :
    ∀ t, t < T → Fixed (p.route t) :=
  fun t ht => stageFixed (prefixBound initial h t (Nat.le_of_lt ht))
    (h.valid t ht) (h.guard t ht)

/-- For a singleton output mask this also certifies the same greedy token. -/
theorem throughOutput {p : Trace} {T : Nat} {out : Stage}
    {D s q B delta : Nat} (pos : 0 < D)
    (drop : D * p.error 0 ≤ s * (q * B) + D * delta)
    (cap : s * (q * B) + D * delta ≤ D * p.seed)
    (h : Conditions p T) (v : Valid out (p.error T)) (g : Guard out (radius p T)) :
    (∀ t, t ≤ T → p.error t ≤ radius p t) ∧
    (∀ t, t < T → Fixed (p.route t)) ∧ Fixed out := by
  have initial := seedBound pos drop cap
  have bound := prefixBound initial h
  exact ⟨bound, allRoutes initial h, stageFixed (bound T (Nat.le_refl _)) v g⟩

/-- Preserves every strict pair when the stronger all-pair gap holds.
    Equal original scores are unconstrained. No mask is needed here. -/
theorem finalOrder {p : Trace} {T : Nat} {d : Stage}
    (initial : p.error 0 ≤ p.seed) (h : Conditions p T)
    (moves : Moves d.width d.base d.changed (err d (p.error T)))
    (gaps : ∀ i j, i < d.width → j < d.width → d.base j < d.base i →
      d.base j + 2 * err d (radius p T) < d.base i) :
    ∀ i j, i < d.width → j < d.width → d.base j < d.base i → d.changed j < d.changed i := by
  have m := movesBound (d := d) (prefixBound initial h T (Nat.le_refl _)) moves
  exact fun i j hi hj lt => pair (gaps i j hi hj lt) (m i hi).1 (m j hj).2

/-- A nonvacuous final greedy decision, with explicit in-range token IDs.
    The changed ID is only assumed to be a maximizer of changed scores. -/
theorem greedyToken {p : Trace} {T : Nat} {d : Stage} {i j : Nat}
    (initial : p.error 0 ≤ p.seed) (h : Conditions p T)
    (moves : Moves d.width d.base d.changed (err d (p.error T)))
    (hi : i < d.width) (hj : j < d.width)
    (best : ∀ k, k < d.width → k ≠ i →
      d.base k + 2 * err d (radius p T) < d.base i)
    (picked : ∀ k, k < d.width → d.changed k ≤ d.changed j) : j = i := by
  have m := movesBound (d := d) (prefixBound initial h T (Nat.le_refl _)) moves
  cases Nat.decEq j i with
  | isTrue hji => exact hji
  | isFalse hji =>
    exact False.elim (Nat.not_lt_of_ge (picked i hi)
      (pair (best j hj hji) (m i hi).1 (m j hj).2))

theorem equalityTie :
    0 + 2 * 1 = (2 : Nat) ∧ 2 ≤ 1 + 1 ∧ 1 ≤ 0 + 1 ∧ ¬ (1 < 1) := by decide

theorem staleRadiusFlip :
    2 + 2 * 1 < (8 : Nat) ∧ 4 * 1 + 0 = 4 ∧
    8 ≤ 4 + 4 ∧ 6 ≤ 2 + 4 ∧ 4 < 6 ∧ ¬ (2 + 2 * 4 < 8) := by decide

/-- Coordinates have been shifted into [0,w]. A fixed denominator clears
    from the comparison. The adversarial pair x=0, y=w is attainable. -/
theorem uniformGap (g q w : Nat) :
    (∀ x y : Nat, x ≤ w → y ≤ w → y * q < g + x * q) ↔ w * q < g := by
  constructor
  · intro h
    have bound := h 0 w (Nat.zero_le _) (Nat.le_refl _)
    rw [Nat.zero_mul] at bound
    exact bound
  · intro h x y _ hy
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right q hy)
      (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

/- The first 16 of 17 IDs have equal scores and use an ID tie break.
   The score gap across the top-16 boundary can be arbitrarily large. -/
def first16 (i : Nat) := decide (i < 16)
def firstScores (m i : Nat) : Nat :=
  match first16 i with
  | true => 2 * m + 1
  | false => 0

/-- Top-1 over two scores, with the left token winning ties. -/
def topTwo (left right : Nat) : Nat := if left < right then 1 else 0

/-- The two second-stage scores have a common shift and a cleared
    denominator. The first score loses D*(e+e) when rank 16 is muted. -/
theorem downstreamFlip (m D e : Nat) (hd : 0 < D) (he : 0 < e) :
    size first16 17 = 16 ∧ Gap 17 first16 (firstScores m) m ∧
    D * e < D * (e + e) ∧ 0 < D * e ∧
    topTwo (D * (e + e)) (D * e) = 0 ∧ topTwo 0 (D * e) = 1 := by
  have hot : D * e < D * (e + e) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right he) hd
  have cold := Nat.mul_pos hd he
  refine ⟨by decide, ?_, hot, cold,
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hot)), ite_eq_left cold⟩
  intro i j _ _ ai aj
  unfold firstScores
  rw [ai, aj]
  change 0 + 2 * m < 2 * m + 1
  rw [Nat.zero_add]
  exact Nat.lt_succ_self _

/- Slots 0,1,...,15 execute zero-based ranks 15,0,...,14. -/
def dispatch : Nat → Nat
  | 0 => 15
  | s + 1 => s

def leftTerm : Nat → Nat
  | 0 => 1
  | 14 => 5
  | _ => 0

def rightTerm : Nat → Nat
  | 15 => 2
  | _ => 0

def afterMute (slot : Nat) (term : Nat → Nat) : Nat :=
  subtotal (fun i => decide (i ≠ slot)) (fun i => term (dispatch i)) 16

theorem dispatchFlip :
    dispatch 0 = 15 ∧ dispatch 15 = 14 ∧
    afterMute 0 leftTerm = 6 ∧ afterMute 0 rightTerm = 0 ∧
    afterMute 15 leftTerm = 1 ∧ afterMute 15 rightTerm = 2 ∧
    topTwo (afterMute 0 leftTerm) (afterMute 0 rightTerm) = 0 ∧
    topTwo (afterMute 15 leftTerm) (afterMute 15 rightTerm) = 1 := by decide

end Route16

#print axioms Route16.regroup
#print axioms Route16.addMul
#print axioms Route16.deletionBound
#print axioms Route16.seedBound
#print axioms Route16.pair
#print axioms Route16.inflate
#print axioms Route16.allPairs
#print axioms Route16.subtotalBound
#print axioms Route16.maxDrift
#print axioms Route16.bitMono
#print axioms Route16.sizeMono
#print axioms Route16.noLastLoss
#print axioms Route16.equalMask
#print axioms Route16.selected
#print axioms Route16.slotStable
#print axioms Route16.movesBound
#print axioms Route16.stageFixed
#print axioms Route16.prefixBound
#print axioms Route16.allRoutes
#print axioms Route16.throughOutput
#print axioms Route16.finalOrder
#print axioms Route16.greedyToken
#print axioms Route16.equalityTie
#print axioms Route16.staleRadiusFlip
#print axioms Route16.uniformGap
#print axioms Route16.downstreamFlip
#print axioms Route16.dispatchFlip
