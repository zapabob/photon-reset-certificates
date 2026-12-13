(* A separate natural arithmetic development. Ranks are 0 through 15.
   Compare only fractions with positive denominators by cross products. *)
From Coq Require Import PeanoNat.
Module Rank16.

Fixpoint mass (p : nat -> nat) (start n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => mass p start k + p (start + k)
  end.

Definition Ranked (p : nat -> nat) :=
  forall i j, i <= j -> j < 16 -> p j <= p i.

Definition LEq (a b c d : nat) := 0 < b /\ 0 < d /\ a * d <= c * b.
Definition Eqv (a b c d : nat) := 0 < b /\ 0 < d /\ a * d = c * b.
Definition Less (a b c d : nat) := 0 < b /\ 0 < d /\ a * d < c * b.

Theorem shiftBound p (ordered : Ranked p) n :
  n <= 8 -> mass p 8 n <= mass p 0 n.
Proof.
  induction n as [|k ih]; intro h.
  - exact (Nat.le_refl 0).
  - change (mass p 8 k + p (8+k) <= mass p 0 k + p (0+k)).
    apply Nat.add_le_mono.
    + apply ih. exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r k) h).
    + apply ordered.
      * apply Nat.add_le_mono. apply Nat.le_0_l. apply Nat.le_refl.
      * change (8 + k < 8 + 8). rewrite <- Nat.add_lt_mono_l. exact h.
Qed.

Theorem splitMass p k n : mass p 0 (k+n) = mass p 0 k + mass p k n.
Proof.
  induction n as [|n ih].
  - now rewrite !Nat.add_0_r.
  - rewrite Nat.add_succ_r.
    change (mass p 0 (k+n) + p (k+n) = mass p 0 k + (mass p k n + p (k+n))).
    now rewrite ih, Nat.add_assoc.
Qed.

Theorem lastLower p (ordered : Ranked p) n :
  n <= 16 -> n * p 15 <= mass p 0 n.
Proof.
  induction n as [|k ih]; intro h.
  - exact (Nat.le_refl 0).
  - rewrite Nat.mul_succ_l.
    change (k * p 15 + p 15 <= mass p 0 k + p k).
    apply Nat.add_le_mono.
    + apply ih. exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r k) h).
    + apply ordered. exact (le_S_n k 15 h). exact (Nat.le_refl 16).
Qed.

Theorem scaleBounds s t : 0 < s -> t <= s ->
  LEq 1 1 (s+t) s /\ LEq (s+t) s 2 1.
Proof.
  intros pos bound. unfold LEq. repeat split; try assumption; try exact (Nat.le_refl 1).
  - rewrite Nat.mul_1_l, Nat.mul_1_r. apply Nat.le_add_r.
  - rewrite Nat.mul_1_r. replace (2*s) with (s+s).
    + apply Nat.add_le_mono. apply Nat.le_refl. exact bound.
    + change (s + s = s + (s + 0)). now rewrite Nat.add_0_r.
Qed.

Theorem rescale a s u : 0 < s -> 0 < u -> Eqv (a*u) (u*s) a s.
Proof.
  intros hs hu. unfold Eqv. split.
  - apply Nat.mul_pos_pos; assumption.
  - split. exact hs. now rewrite Nat.mul_assoc.
Qed.

Theorem correctedLarger a s t : 0 < s -> 0 < a -> 0 < t -> Less a (s+t) a s.
Proof.
  intros hs ha ht.
  assert (lt : s < s+t).
  { rewrite <- (Nat.add_0_r s) at 1. rewrite <- Nat.add_lt_mono_l. exact ht. }
  unfold Less. split. exact (Nat.lt_trans _ _ _ hs lt).
  split. exact hs. rewrite <- Nat.mul_lt_mono_pos_l by exact ha. exact lt.
Qed.

Theorem orderedScale p (ordered : Ranked p) : 0 < mass p 0 8 ->
  LEq 1 1 (mass p 0 16) (mass p 0 8) /\ LEq (mass p 0 16) (mass p 0 8) 2 1.
Proof.
  intro hs. replace 16 with (8 + 8) by reflexivity.
  rewrite (splitMass p 8 8). apply scaleBounds. exact hs.
  apply shiftBound. exact ordered. apply Nat.le_refl.
Qed.

Theorem rank16Gap p : 0 < mass p 0 8 -> 0 < p 15 ->
  Less (p 15) (mass p 0 16) (p 15) (mass p 0 8).
Proof.
  intros hs hq. replace 16 with (8 + 8) by reflexivity.
  rewrite (splitMass p 8 8). apply correctedLarger. exact hs. exact hq.
  change (0 < mass p 8 7 + p 15).
  eapply Nat.lt_le_trans. exact hq. apply Nat.le_add_l.
Qed.

Theorem lastIncrement q s c m : 0 < s -> 0 < q -> 0 < c ->
  Less m s (m + q*c) s.
Proof.
  intros hs hq hc. unfold Less. split. exact hs. split. exact hs.
  rewrite <- Nat.mul_lt_mono_pos_r by exact hs.
  rewrite <- (Nat.add_0_r m) at 1. rewrite <- Nat.add_lt_mono_l.
  exact (Nat.mul_pos_pos _ _ hq hc).
Qed.

Definition coordinate (p c : nat -> nat) (n : nat) :=
  mass (fun i => p i * c i) 0 n.

Theorem positiveCoordinate p c : 0 < mass p 0 8 -> 0 < p 15 -> 0 < c 15 ->
  Less (coordinate p c 15) (mass p 0 8) (coordinate p c 16) (mass p 0 8).
Proof.
  intros hs hq hc. exact (lastIncrement _ _ _ (coordinate p c 15) hs hq hc).
Qed.

Theorem lastBounds p (ordered : Ranked p) : 0 < mass p 0 8 ->
  LEq (p 15) (mass p 0 8) 1 8 /\ LEq (p 15) (mass p 0 16) 1 16.
Proof.
  intro hs.
  assert (hu : 0 < mass p 0 16).
  { change (0 < mass p 0 (8+8)). rewrite splitMass.
    eapply Nat.lt_le_trans. exact hs. apply Nat.le_add_r. }
  unfold LEq. split.
  - split. exact hs. split. apply Nat.lt_0_succ.
    rewrite Nat.mul_comm, Nat.mul_1_l.
    apply lastLower. exact ordered. repeat constructor.
  - split. exact hu. split. apply Nat.lt_0_succ.
    rewrite Nat.mul_comm, Nat.mul_1_l.
    apply lastLower. exact ordered. apply Nat.le_refl.
Qed.

Theorem flatMass q n : mass (fun _ => q) 0 n = n*q.
Proof.
  induction n as [|k ih].
  - reflexivity.
  - rewrite Nat.mul_succ_l. cbn [mass]. now rewrite ih.
Qed.

Theorem equalRanks q : 0 < q ->
  Eqv q (mass (fun _ => q) 0 8) 1 8 /\ Eqv q (mass (fun _ => q) 0 16) 1 16.
Proof.
  intro pos. rewrite !flatMass. unfold Eqv. split.
  - split. apply Nat.mul_pos_pos. apply Nat.lt_0_succ. exact pos.
    split. apply Nat.lt_0_succ. rewrite Nat.mul_1_l. apply Nat.mul_comm.
  - split. apply Nat.mul_pos_pos. apply Nat.lt_0_succ. exact pos.
    split. apply Nat.lt_0_succ. rewrite Nat.mul_1_l. apply Nat.mul_comm.
Qed.

Definition uniform (_ : nat) := 1.
Definition leftScore (i : nat) := if Nat.eqb i 0 then 1 else 0.
Definition rightScore (i : nat) := if Nat.eqb i 15 then 2 else 0.

Theorem oppositeExample :
  Ranked uniform /\
  Less (coordinate uniform rightScore 15) (mass uniform 0 8)
       (coordinate uniform leftScore 15) (mass uniform 0 8) /\
  Less (coordinate uniform leftScore 16) (mass uniform 0 8)
       (coordinate uniform rightScore 16) (mass uniform 0 8).
Proof.
  split. intros i j _ _. exact (Nat.le_refl 1).
  change (Less 0 8 1 8 /\ Less 1 8 2 8).
  unfold Less. repeat split; repeat constructor.
Qed.

End Rank16.

Print Assumptions Rank16.shiftBound.
Print Assumptions Rank16.splitMass.
Print Assumptions Rank16.lastLower.
Print Assumptions Rank16.scaleBounds.
Print Assumptions Rank16.rescale.
Print Assumptions Rank16.correctedLarger.
Print Assumptions Rank16.orderedScale.
Print Assumptions Rank16.rank16Gap.
Print Assumptions Rank16.lastIncrement.
Print Assumptions Rank16.positiveCoordinate.
Print Assumptions Rank16.lastBounds.
Print Assumptions Rank16.flatMass.
Print Assumptions Rank16.equalRanks.
Print Assumptions Rank16.oppositeExample.
