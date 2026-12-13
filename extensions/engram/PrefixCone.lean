/-!
Local dependency of the PLE path at a fixed prefix. The table includes
fixed EOS handling and the two- and three-token lookups. Missing tokens
and normalized history rows use fixed values indexed by distance before
time zero. A gate, a normalization, a convolution, and a four-stream mixer
are shared deterministic functions. Each has only the inputs shown.
Prefix causality of the incoming hidden state is a separate hypothesis.
-/
namespace PrefixCone

structure Four (A : Type) where
  a : A
  b : A
  c : A
  d : A

variable {X E A Z : Type}

def Same (x y : Nat → X) (n : Nat) : Prop :=
  ∀ i, i < n → x i = y i

def Causal (f : (Nat → X) → Nat → Z) : Prop :=
  ∀ x y t, Same x y (t+1) → f x t = f y t

def tap (init s : Nat → X) (t lag : Nat) : X :=
  if lag ≤ t then s (t - lag) else init (lag - t)

def lookup (init : Nat → X) (table : X → X → X → E) (x : Nat → X) (t : Nat) : E :=
  table (x t) (tap init x t 1) (tap init x t 2)

def inject (init : Nat → X) (table : X → X → X → E)
    (hidden : (Nat → X) → Nat → Four A) (gate : Four A → E → Four A)
    (x : Nat → X) (t : Nat) : Four A :=
  gate (hidden x t) (lookup init table x t)

def block (init : Nat → X) (hist : Nat → Four A) (table : X → X → X → E)
    (hidden : (Nat → X) → Nat → Four A) (gate : Four A → E → Four A)
    (norm : Four A → Four A)
    (kernel : Four A → Four A → Four A → Four A → Four A)
    (add : Four A → Four A → Four A → Four A) (mix : Four A → Four A)
    (x : Nat → X) (t : Nat) : Four A :=
  let g := inject init table hidden gate x
  let v := fun i => norm (g i)
  mix (add (hidden x t) (g t) (kernel (v t) (tap hist v t 3) (tap hist v t 6) (tap hist v t 9)))

def predict (seed : X) (head : Four A → X)
    (signal : (Nat → X) → Nat → Four A) (x : Nat → X) : Nat → X
  | 0 => seed
  | t+1 => head (signal x t)

theorem tapSame (init x y : Nat → X) (t lag : Nat) (h : Same x y (t+1)) :
    tap init x t lag = tap init y t lag := by
  unfold tap
  rw [h (t - lag) (Nat.lt_succ_of_le (Nat.sub_le _ _))]

theorem lookupCausal (init : Nat → X) (table : X → X → X → E) :
    Causal (lookup init table) := by
  intro x y t h
  unfold lookup
  rw [h t (Nat.lt_succ_self _), tapSame init x y t 1 h, tapSame init x y t 2 h]

theorem injectCausal (init : Nat → X) (table : X → X → X → E)
    (hidden : (Nat → X) → Nat → Four A) (gate : Four A → E → Four A)
    (hc : Causal hidden) : Causal (inject init table hidden gate) := by
  intro x y t h
  unfold inject
  rw [hc x y t h, lookupCausal init table x y t h]

theorem blockCausal (init : Nat → X) (hist : Nat → Four A) (table : X → X → X → E)
    (hidden : (Nat → X) → Nat → Four A) (gate : Four A → E → Four A)
    (norm : Four A → Four A)
    (kernel : Four A → Four A → Four A → Four A → Four A)
    (add : Four A → Four A → Four A → Four A) (mix : Four A → Four A)
    (hc : Causal hidden) : Causal (block init hist table hidden gate norm kernel add mix) := by
  intro x y t h
  let g := inject init table hidden gate
  let v := fun u i => norm (g u i)
  have hg : Causal g := injectCausal init table hidden gate hc
  have hv : Same (v x) (v y) (t+1) := by
    intro i hi
    have pre : Same x y (i+1) := fun j hj => h j (Nat.lt_of_lt_of_le hj hi)
    exact congrArg norm (hg x y i pre)
  change mix (add (hidden x t) (g x t)
      (kernel (v x t) (tap hist (v x) t 3) (tap hist (v x) t 6) (tap hist (v x) t 9))) =
    mix (add (hidden y t) (g y t)
      (kernel (v y t) (tap hist (v y) t 3) (tap hist (v y) t 6) (tap hist (v y) t 9)))
  rw [hc x y t h, hg x y t h, hv t (Nat.lt_succ_self _),
      tapSame hist _ _ t 3 hv, tapSame hist _ _ t 6 hv, tapSame hist _ _ t 9 hv]

/- Use blockCausal for signal. The prediction at n can use only indices < n. -/
theorem nextStrict (seed : X) (head : Four A → X)
    (signal : (Nat → X) → Nat → Four A) (hc : Causal signal) :
    ∀ x y n, Same x y n → predict seed head signal x n = predict seed head signal y n := by
  intro x y n h
  cases n with
  | zero => rfl
  | succ t => exact congrArg head (hc x y t h)

/- A rejected candidate at 1 must never populate the predecessor of row 0
   on replay. The last conjunct deliberately violates fixed initialization. -/
theorem staleHistory :
    let x := fun _ : Nat => 0
    let y := fun i : Nat => i
    let table := fun (_ a _ : Nat) => a
    Same x y 1 ∧
      lookup (fun _ => 0) table x 0 = lookup (fun _ => 0) table y 0 ∧
      lookup (fun _ => x 1) table x 0 ≠ lookup (fun _ => y 1) table y 0 := by
  intro x y table
  refine ⟨?_, rfl, ?_⟩
  · intro i hi
    have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rfl
  · intro e
    change (0 : Nat) = 1 at e
    exact Nat.noConfusion e

end PrefixCone
#print axioms PrefixCone.tapSame
#print axioms PrefixCone.lookupCausal
#print axioms PrefixCone.injectCausal
#print axioms PrefixCone.blockCausal
#print axioms PrefixCone.nextStrict
#print axioms PrefixCone.staleHistory
