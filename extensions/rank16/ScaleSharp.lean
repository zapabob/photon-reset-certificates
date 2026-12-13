/- Exact scalar bounds in integer units. The variables a and b partition
   a positive D. No division, derivative, real-number or model semantics. -/
import Rank16

namespace ScaleSharp

def gap (x y : Nat) := (x - y) + (y - x)

-- Use the elementary multiplication proof from Rank16 to avoid importing
-- propext through the library versions of these arithmetic lemmas.
theorem addMul (x y z : Nat) : (x+y)*z = x*z + y*z := by
  rw [Nat.mul_comm (x+y), Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

theorem mulLeftComm (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← Rank16.mulAssoc, Nat.mul_comm x y, Rank16.mulAssoc]

theorem gapDistance {x y : Nat} (h : x ≤ y) : x + gap x y = y := by
  unfold gap
  induction x generalizing y with
  | zero => rw [Nat.zero_sub, Nat.sub_zero, Nat.zero_add, Nat.zero_add]
  | succ x ih =>
    cases y with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ y =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.succ_add]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem squareSum (x y : Nat) :
    (x+y)*(x+y) = (x*x + y*y) + (x*y + x*y) := by
  rw [addMul, Nat.mul_add, Nat.mul_add y x y, Nat.mul_comm y x]
  rw [Nat.add_assoc, Nat.add_comm (x*y) (y*y), Nat.add_left_comm (x*y) (y*y),
      ← Nat.add_assoc]

theorem orderedGap {x y g : Nat} (sum : x+g = y) :
    x*x + y*y = (x*y + x*y) + g*g := by
  subst y
  rw [squareSum, Nat.mul_add x x g]
  rw [Nat.add_assoc (x*x) (g*g), Nat.add_comm (g*g),
      ← Nat.add_assoc (x*x) (x*g+x*g), ← Nat.add_assoc (x*x) _ (g*g),
      ← Nat.add_assoc (x*x) (x*x), Nat.add_assoc (x*x) (x*g),
      Nat.add_left_comm (x*g) (x*x), ← Nat.add_assoc (x*x) (x*x)]

theorem squareGap (x y : Nat) :
    x*x + y*y = (x*y + x*y) + gap x y * gap x y := by
  cases Nat.le_total x y with
  | inl h => exact orderedGap (gapDistance h)
  | inr h =>
    have swap : gap x y = gap y x := Nat.add_comm _ _
    rw [swap, Nat.add_comm (x*x), Nat.mul_comm x y]
    exact orderedGap (gapDistance h)

theorem baseIdentity (a b : Nat) :
    (a+b)*(a+b) = 4*(a*b) + gap a b * gap a b := by
  rw [squareSum, squareGap]
  have four : 4*(a*b) = (a*b+a*b)+(a*b+a*b) := by
    rw [show 4 = 2+2 from rfl, addMul, Nat.two_mul]
  rw [four]
  exact Nat.add_right_comm _ _ _

theorem scaledSquare (x : Nat) : (3*x)*(3*x) = 9*(x*x) := by
  rw [Rank16.mulAssoc 3 x (3*x), mulLeftComm x 3 x, ← Rank16.mulAssoc 3 3]

theorem regroup (x y z : Nat) :
    9*((x+y)+(z+z)) = (8*x + 18*z) + (x + 9*y) := by
  rw [Nat.mul_add, Nat.mul_add 9 x y, Nat.mul_add 9 z z, ← addMul 9 9 z]
  have nine : 9*x = 8*x + x := Nat.succ_mul 8 x
  have eighteen : (9+9)*z = 18*z := rfl
  rw [nine, eighteen]
  rw [Nat.add_assoc (8*x) x, Nat.add_right_comm (8*x)]

theorem correctedIdentity (a b : Nat) :
    9*((a+b)*(a+b)) =
      (16*(a*b) + 8*(a*(a+b))) + gap a (3*b) * gap a (3*b) := by
  have cross : a*(3*b) + a*(3*b) = 6*(a*b) := by
    rw [mulLeftComm a 3 b, ← addMul 3 3]
  have split := squareGap a (3*b)
  rw [scaledSquare, cross] at split
  rw [squareSum, regroup, split]
  rw [← Nat.add_assoc, Nat.add_assoc (8*(a*a)) (18*(a*b)),
      ← addMul 18 6, Nat.mul_add a a b, Nat.mul_add 8 (a*a) (a*b),
      Nat.add_left_comm (16*(a*b)) (8*(a*a)), ← addMul 16 8]

-- u = a / D and t = m / D. These bounds hold even without a ≥ b.
theorem bounds {D a b m : Nat} (pos : 0 < D) (sum : a+b = D) (tail : m ≤ D) :
    0 < D*D ∧ 4*(a*b) ≤ D*D ∧ 16*(a*b) + 8*(a*m) ≤ 9*(D*D) := by
  subst D
  refine ⟨Nat.mul_pos pos pos, ?_, ?_⟩
  · rw [baseIdentity]
    exact Nat.le_add_right _ _
  · have step := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left a tail)
    rw [correctedIdentity]
    exact Nat.le_trans (Nat.add_le_add_left step (16*(a*b))) (Nat.le_add_right _ _)

theorem attained :
    (4*(1*1) = (1+1)*(1+1)) ∧
    (3+1 = 4 ∧ 4 ≤ (4 : Nat) ∧ 16*(3*1) + 8*(3*4) = 9*(4*4)) := by decide

end ScaleSharp

#print axioms ScaleSharp.addMul
#print axioms ScaleSharp.mulLeftComm
#print axioms ScaleSharp.gapDistance
#print axioms ScaleSharp.squareSum
#print axioms ScaleSharp.orderedGap
#print axioms ScaleSharp.squareGap
#print axioms ScaleSharp.baseIdentity
#print axioms ScaleSharp.scaledSquare
#print axioms ScaleSharp.regroup
#print axioms ScaleSharp.correctedIdentity
#print axioms ScaleSharp.bounds
#print axioms ScaleSharp.attained
