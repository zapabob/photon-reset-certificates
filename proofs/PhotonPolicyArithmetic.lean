import PhotonRecGenPeano

/-!
Argument-order bridge for the custom Peano multiplication.
The policy multiplies radius by gain; the finite-prefix module multiplies
gain by radius.  These equalities are proved from the supplied recursive
addition and multiplication, with explicit induction and rewriting only.
-/

namespace PhotonPolicyBridge.Arithmetic

open Nat (zero succ)
open PhotonRecGenPeano

theorem addMiddleSwap (a b c : Nat) :
    add (add a b) c = add (add a c) b := by
  rw [addAssoc, addComm b c, ← addAssoc]

#print axioms addMiddleSwap

theorem mulZeroRight (a : Nat) : mul a zero = zero := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

#print axioms mulZeroRight

theorem mulSuccRight (a b : Nat) :
    mul a (succ b) = add (mul a b) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (mul a (succ b)) (succ b) =
      add (add (mul a b) b) (succ a)
    rw [ih]
    change succ (add (add (mul a b) a) b) =
      succ (add (add (mul a b) b) a)
    exact congrArg succ (addMiddleSwap (mul a b) a b)

#print axioms mulSuccRight

theorem mulComm (a b : Nat) : mul a b = mul b a := by
  induction a with
  | zero => exact (mulZeroRight b).symm
  | succ a ih =>
    change add (mul a b) b = mul b (succ a)
    rw [ih, mulSuccRight]

#print axioms mulComm

end PhotonPolicyBridge.Arithmetic
