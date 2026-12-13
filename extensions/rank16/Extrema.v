(* Sharp equality cases on a finite ordered row, by induction on its sums. *)
From Coq Require Import PeanoNat.
Require Rank16.
Import Rank16.Rank16.

Module Extrema.

Definition Flat (p : nat -> nat) := 0 < p 15 /\ forall i, i < 16 -> p i = p 15.

Theorem equalParts a b c d : a <= c -> b <= d -> a+b = c+d -> a = c /\ b = d.
Proof.
  intros ac bd sum.
  split.
  - apply Nat.le_antisymm. exact ac.
    apply (proj2 (Nat.add_le_mono_r _ _ b)). rewrite sum.
    apply Nat.add_le_mono. apply Nat.le_refl. exact bd.
  - apply Nat.le_antisymm. exact bd.
    apply (proj2 (Nat.add_le_mono_l _ _ a)). rewrite sum.
    apply Nat.add_le_mono. exact ac. apply Nat.le_refl.
Qed.

Theorem sumRigidity f g a b n :
  (forall i, i < n -> f (a+i) <= g (b+i)) ->
  mass f a n <= mass g b n /\
  (mass f a n = mass g b n -> forall i, i < n -> f (a+i) = g (b+i)).
Proof.
  induction n as [|n ih]; intro le.
  - split. exact (Nat.le_refl 0).
    intros _ i hi. exfalso. exact (Nat.nlt_0_r i hi).
  - destruct (ih (fun i hi => le i (Nat.lt_lt_succ_r _ _ hi))) as [prev same].
    pose proof (le n (Nat.lt_succ_diag_r _)) as last.
    cbn [mass]. split.
    + apply Nat.add_le_mono; assumption.
    + intros sum i hi.
      destruct (equalParts _ _ _ _ prev last sum) as [eq1 eq2].
      pose proof (proj1 (Nat.lt_succ_r i n) hi) as bound.
      destruct (proj1 (Nat.lt_eq_cases i n) bound) as [lt|eq].
      * exact (same eq1 i lt).
      * now subst i.
Qed.

Theorem constantPrefix p :
  (forall i, i < 16 -> p i = p 15) ->
  forall n, n <= 16 -> mass p 0 n = n * p 15.
Proof.
  intros same n. induction n as [|n ih]; intro hn.
  - reflexivity.
  - rewrite Nat.mul_succ_l.
    change (mass p 0 n + p n = n * p 15 + p 15).
    rewrite (ih (Nat.le_trans _ _ _ (Nat.le_succ_diag_r n) hn)), (same n hn).
    reflexivity.
Qed.

Theorem flatFromEnds p :
  Ranked p -> 0 < mass p 0 8 -> p 0 <= p 15 -> Flat p.
Proof.
  intros ordered hs ends.
  assert (same : forall i, i < 16 -> p i = p 15).
  { intros i hi. apply Nat.le_antisymm.
    - eapply Nat.le_trans. exact (ordered 0 i (Nat.le_0_l _) hi). exact ends.
    - exact (ordered i 15 (proj1 (Nat.lt_succ_r _ _) hi) (Nat.le_refl 16)). }
  split. 2: exact same.
  apply Nat.neq_0_lt_0. intro zero.
  rewrite (constantPrefix p same 8) in hs by repeat constructor.
  rewrite zero, Nat.mul_0_r in hs.
  exact (Nat.lt_irrefl _ hs).
Qed.

Theorem flatFromLast p :
  Ranked p -> 0 < mass p 0 8 -> forall n, 0 < n -> n <= 16 ->
  Eqv (p 15) (mass p 0 n) 1 n -> Flat p.
Proof.
  intros ordered hs n pos hn [_ [_ eq]].
  rewrite Nat.mul_comm, Nat.mul_1_l, <- flatMass in eq.
  assert (le : forall i, i < n -> p 15 <= p i).
  { intros i hi. apply ordered. 2: exact (Nat.le_refl 16).
    apply (proj1 (Nat.lt_succ_r i 15)).
    exact (Nat.lt_le_trans _ _ _ hi hn). }
  pose proof (proj2 (sumRigidity (fun _ => p 15) p 0 0 n le) eq 0 pos) as first.
  apply flatFromEnds; try assumption.
  change (p 15 = p 0) in first. now rewrite first.
Qed.

Theorem flatFromRatio p :
  Ranked p -> 0 < mass p 0 8 -> Eqv (mass p 0 16) (mass p 0 8) 2 1 -> Flat p.
Proof.
  intros ordered hs [_ [_ eq]].
  rewrite Nat.mul_1_r in eq.
  change (mass p 0 (8+8) = mass p 0 8 + (mass p 0 8 + 0)) in eq.
  rewrite (splitMass p 8 8), Nat.add_0_r in eq.
  apply (proj1 (Nat.add_cancel_l _ _ (mass p 0 8))) in eq.
  assert (le : forall i, i < 8 -> p (8+i) <= p (0+i)).
  { intros i hi. apply ordered.
    - apply Nat.add_le_mono. apply Nat.le_0_l. apply Nat.le_refl.
    - change (8+i < 8+8). rewrite <- Nat.add_lt_mono_l. exact hi. }
  pose proof (proj2 (sumRigidity p p 8 0 8 le) eq) as each.
  assert (first : p 8 = p 0) by (apply (each 0); repeat constructor).
  assert (last : p 15 = p 7) by exact (each 7 (Nat.le_refl 8)).
  apply flatFromEnds; try assumption.
  rewrite <- first, last. apply ordered; repeat constructor.
Qed.

Theorem upperEquality p : Ranked p -> 0 < mass p 0 8 ->
  (Eqv (p 15) (mass p 0 8) 1 8 <-> Flat p) /\
  (Eqv (p 15) (mass p 0 16) 1 16 <-> Flat p) /\
  (Eqv (mass p 0 16) (mass p 0 8) 2 1 <-> Flat p).
Proof.
  intros ordered hs.
  split.
  - split.
    + apply flatFromLast; try assumption; repeat constructor.
    + intros [_ same]. unfold Eqv. split. exact hs. split. apply Nat.lt_0_succ.
      rewrite (constantPrefix p same 8) by repeat constructor.
      rewrite Nat.mul_1_l. apply Nat.mul_comm.
  - split.
    + split.
      * apply flatFromLast; try assumption; repeat constructor.
      * intros [hq same]. rewrite (constantPrefix p same 16) by repeat constructor.
        unfold Eqv. split. apply Nat.mul_pos_pos. apply Nat.lt_0_succ. exact hq.
        split. apply Nat.lt_0_succ. rewrite Nat.mul_1_l. apply Nat.mul_comm.
    + split.
      * exact (flatFromRatio p ordered hs).
      * intros [_ same]. unfold Eqv. split. exact hs. split. apply Nat.lt_0_succ.
        rewrite (constantPrefix p same 16), (constantPrefix p same 8) by repeat constructor.
        rewrite Nat.mul_1_r, Nat.mul_assoc. reflexivity.
Qed.

Theorem massZero p a n : mass p a n = 0 <-> forall i, i < n -> p (a+i) = 0.
Proof.
  induction n as [|n ih].
  - split. intros _ i hi. exfalso. exact (Nat.nlt_0_r i hi). reflexivity.
  - cbn [mass]. split.
    + intros eq i hi.
      destruct (equalParts 0 0 _ _ (Nat.le_0_l _) (Nat.le_0_l _) (eq_sym eq)) as [first last].
      pose proof (proj1 (Nat.lt_succ_r i n) hi) as bound.
      destruct (proj1 (Nat.lt_eq_cases i n) bound) as [lt|same].
      * exact (proj1 ih (eq_sym first) i lt).
      * subst i. exact (eq_sym last).
    + intro h. rewrite (proj2 ih (fun i hi => h i (Nat.lt_lt_succ_r _ _ hi))).
      rewrite (h n (Nat.lt_succ_diag_r _)). reflexivity.
Qed.

Theorem lowerScale p : 0 < mass p 0 8 ->
  (Eqv (mass p 0 16) (mass p 0 8) 1 1 <-> forall i, i < 8 -> p (8+i) = 0).
Proof.
  intro hs.
  assert (split : mass p 0 16 = mass p 0 8 + mass p 8 8) by exact (splitMass p 8 8).
  split.
  - intros [_ [_ eq]]. rewrite Nat.mul_1_r, Nat.mul_1_l, split in eq.
    apply (proj1 (massZero p 8 8)).
    apply (proj1 (Nat.add_cancel_l _ _ (mass p 0 8))).
    now rewrite Nat.add_0_r.
  - intro same. unfold Eqv. split. exact hs. split. apply Nat.lt_0_succ.
    now rewrite Nat.mul_1_r, Nat.mul_1_l, split, (proj2 (massZero p 8 8) same), Nat.add_0_r.
Qed.

Theorem zeroCoefficient q d : 0 < d -> (Eqv q d 0 1 <-> q = 0).
Proof.
  intro hd. unfold Eqv. rewrite Nat.mul_1_r, Nat.mul_0_l.
  split. intros [_ [_ eq]]. exact eq.
  intro eq. split. exact hd. split. apply Nat.lt_0_succ. exact eq.
Qed.

End Extrema.

Print Assumptions Extrema.equalParts.
Print Assumptions Extrema.sumRigidity.
Print Assumptions Extrema.constantPrefix.
Print Assumptions Extrema.flatFromEnds.
Print Assumptions Extrema.flatFromLast.
Print Assumptions Extrema.flatFromRatio.
Print Assumptions Extrema.upperEquality.
Print Assumptions Extrema.massZero.
Print Assumptions Extrema.lowerScale.
Print Assumptions Extrema.zeroCoefficient.
