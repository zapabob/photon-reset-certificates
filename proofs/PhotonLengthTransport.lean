import PhotonRecGenPeano
import PhotonPolicyArithmetic

/-!
Finite length transport in natural ticks. A certificate supplies a family of
partitions. Source speeds are rounded up and target speeds down. Pointwise
control, the upper length budget and separation of every smaller target tick
are assumptions. Establishing them from analytic paths, norms or quadrature
requires separate arguments. No real analysis is encoded here.
-/

namespace PhotonLengthTransport
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPolicyBridge.Arithmetic

def two : Nat := succ (succ zero)

def sum (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec zero (fun i s => add s (f i)) n

/-- E bounds the source distance, J is the proposed least upper target tick
and L bounds the gain. At precision m, n m is the number of intervals.
The last field requires a strict witness beyond every fixed slack c for
each proposed upper tick k below J. -/
structure Transport (E J L : Nat) where
  n : Nat → Nat
  a : Nat → Nat → Nat
  b : Nat → Nat → Nat
  pointwise : ∀ m i, Le (succ i) (n m) → Le (b m i) (mul (a m i) L)
  sourceBound : ∀ m, Le (sum (a m) (n m)) (mul (n m) (add (mul m E) two))
  targetLower : ∀ k, Le (succ k) J → ∀ c, ∃ m,
    Le (succ (mul (n m) (add (mul m k) c))) (sum (b m) (n m))

theorem addMul (a b c : Nat) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change add (mul (add a b) c) c = add (mul a c) (add (mul b c) c)
    rw [ih, addAssoc]

theorem mulAssoc (a b c : Nat) :
    mul (mul a b) c = mul a (mul b c) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change mul (add (mul a b) b) c = add (mul a (mul b c)) (mul b c)
    rw [addMul, ih]

/-- Sum the pointwise inequalities before applying the common gain. -/
theorem sumBound (a b : Nat → Nat) (n L : Nat)
    (pointwise : ∀ i, Le (succ i) n → Le (b i) (mul (a i) L)) :
    Le (sum b n) (mul (sum a n) L) := by
  induction n with
  | zero => exact leRefl zero
  | succ n ih =>
    have prev := ih (fun i hi => pointwise i (leTrans hi (leSucc n)))
    change Le (add (sum b n) (b n)) (mul (add (sum a n) (a n)) L)
    rw [addMul]
    exact addMono prev (pointwise n (leRefl (succ n)))

/-- The two extra source ticks per interval contribute exactly 2L
to the per-interval budget at every precision. -/
theorem scaledBound {E J L : Nat} (h : Transport E J L) (m : Nat) :
    Le (sum (h.b m) (h.n m))
      (mul (h.n m) (add (mul m (mul E L)) (mul two L))) := by
  have bound := leTrans (sumBound (h.a m) (h.b m) (h.n m) L (h.pointwise m))
    (mulMono L (h.sourceBound m))
  rw [mulAssoc, addMul, mulAssoc] at bound
  exact bound

theorem leOfNotGt (a b : Nat) : (Le (succ b) a → False) → Le a b := by
  induction a generalizing b with
  | zero => exact fun _ => True.intro
  | succ a ih =>
    cases b with
    | zero => exact fun h => False.elim (h True.intro)
    | succ b => exact ih b

theorem noSuccessor (a : Nat) : Le (succ a) a → False :=
  Nat.rec (motive := fun k => Le (succ k) k → False)
    (fun h => h) (fun _ ih => ih) a

/-- If E L were below J, the target witness with slack 2L would
strictly exceed the upper bound at the very same precision. -/
theorem transportBound {E J L : Nat} (h : Transport E J L) :
    Le J (mul E L) := by
  apply leOfNotGt
  intro small
  obtain ⟨m, lower⟩ := h.targetLower (mul E L) small (mul two L)
  exact noSuccessor _ (leTrans lower (scaledBound h m))

/-- The two transports may use entirely different partitions.
The joining triangle inequality is an independent metric premise. -/
theorem triangleBound {E J L d H B Pre : Nat}
    (state : Transport E J L) (residual : Transport d H B)
    (triangle : Le Pre (add J H)) :
    Le Pre (add (mul E L) (mul d B)) :=
  leTrans triangle (addMono (transportBound state) (transportBound residual))

/-- info: 'PhotonLengthTransport.addMul' does not depend on any axioms -/
#guard_msgs in
#print axioms addMul

/-- info: 'PhotonLengthTransport.mulAssoc' does not depend on any axioms -/
#guard_msgs in
#print axioms mulAssoc

/-- info: 'PhotonLengthTransport.sumBound' does not depend on any axioms -/
#guard_msgs in
#print axioms sumBound

/-- info: 'PhotonLengthTransport.scaledBound' does not depend on any axioms -/
#guard_msgs in
#print axioms scaledBound

/-- info: 'PhotonLengthTransport.leOfNotGt' does not depend on any axioms -/
#guard_msgs in
#print axioms leOfNotGt

/-- info: 'PhotonLengthTransport.noSuccessor' does not depend on any axioms -/
#guard_msgs in
#print axioms noSuccessor

/-- info: 'PhotonLengthTransport.transportBound' does not depend on any axioms -/
#guard_msgs in
#print axioms transportBound

/-- info: 'PhotonLengthTransport.triangleBound' does not depend on any axioms -/
#guard_msgs in
#print axioms triangleBound

end PhotonLengthTransport
