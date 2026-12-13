(* The polynomial identities and comparisons are statements about nat.
   ring generates a proof term checked by the kernel. No real division. *)
From Coq Require Import Arith Ring.
Module ScaleSharp.

Definition gap (x y : nat) := (x-y) + (y-x).

Theorem squareSum x y :
  (x+y)*(x+y) = (x*x + y*y) + (x*y + x*y).
Proof. ring. Qed.

Theorem orderedGap x y g : x+g = y ->
  x*x + y*y = (x*y + x*y) + g*g.
Proof. intros eq. subst y. ring. Qed.

Theorem squareGap x y :
  x*x + y*y = (x*y + x*y) + gap x y * gap x y.
Proof.
  unfold gap. destruct (Nat.le_ge_cases x y) as [h|h].
  - rewrite (proj2 (Nat.sub_0_le x y) h), Nat.add_0_l.
    apply orderedGap. rewrite Nat.add_comm. exact (Nat.sub_add _ _ h).
  - rewrite (proj2 (Nat.sub_0_le y x) h), Nat.add_0_r.
    rewrite (Nat.add_comm (x*x) (y*y)), (Nat.mul_comm x y).
    apply orderedGap. rewrite Nat.add_comm. exact (Nat.sub_add _ _ h).
Qed.

Theorem baseIdentity a b :
  (a+b)*(a+b) = 4*(a*b) + gap a b * gap a b.
Proof. rewrite squareSum, squareGap. ring. Qed.

Theorem scaledSquare x : (3*x)*(3*x) = 9*(x*x).
Proof. ring. Qed.

Theorem regroup x y z :
  9*((x+y)+(z+z)) = (8*x+18*z) + (x+9*y).
Proof. ring. Qed.

Theorem correctedIdentity a b :
  9*((a+b)*(a+b)) =
  (16*(a*b) + 8*(a*(a+b))) + gap a (3*b) * gap a (3*b).
Proof.
  pose proof (squareGap a (3*b)) as split.
  rewrite scaledSquare in split.
  rewrite squareSum, regroup, split. ring.
Qed.

Theorem bounds D a b m : 0 < D -> a+b = D -> m <= D ->
  0 < D*D /\ 4*(a*b) <= D*D /\ 16*(a*b) + 8*(a*m) <= 9*(D*D).
Proof.
  intros pos eq tail. subst D.
  split. apply Nat.mul_pos_pos; exact pos.
  split.
  - rewrite baseIdentity. apply Nat.le_add_r.
  - rewrite correctedIdentity.
    eapply Nat.le_trans. 2: apply Nat.le_add_r.
    apply Nat.add_le_mono. apply Nat.le_refl.
    apply Nat.mul_le_mono_l. apply Nat.mul_le_mono_l. exact tail.
Qed.

Theorem attained :
  (4*(1*1) = (1+1)*(1+1)) /\
  (3+1 = 4 /\ 4 <= 4 /\ 16*(3*1) + 8*(3*4) = 9*(4*4)).
Proof. repeat split; reflexivity. Qed.

End ScaleSharp.

Print Assumptions ScaleSharp.squareSum.
Print Assumptions ScaleSharp.orderedGap.
Print Assumptions ScaleSharp.squareGap.
Print Assumptions ScaleSharp.baseIdentity.
Print Assumptions ScaleSharp.scaledSquare.
Print Assumptions ScaleSharp.regroup.
Print Assumptions ScaleSharp.correctedIdentity.
Print Assumptions ScaleSharp.bounds.
Print Assumptions ScaleSharp.attained.
