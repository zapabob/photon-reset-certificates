(* All probabilities are finite frequencies over 180 atoms.
   This proof uses natural-numeral cross products. *)
From Coq Require Import PeanoNat.
Module Holm180.

Definition bit (v : bool) := if v then 1 else 0.
Fixpoint count (p : nat -> bool) (n : nat) : nat :=
  match n with 0 => 0 | S k => count p k + bit (p k) end.

Theorem bounded p n : count p n <= n.
Proof.
  induction n as [|n ih].
  - apply Nat.le_refl.
  - change (count p n + bit (p n) <= S n).
    rewrite <- Nat.add_1_r. apply Nat.add_le_mono. exact ih.
    destruct (p n). apply Nat.le_refl. apply Nat.le_0_l.
Qed.

Theorem subset p q : (forall i, p i = true -> q i = true) ->
  forall n, count p n <= count q n.
Proof.
  intros h n. induction n as [|n ih].
  - apply Nat.le_refl.
  - cbn [count]. apply Nat.add_le_mono. exact ih.
    destruct (p n) eqn:e.
    + rewrite (h n e). apply Nat.le_refl.
    + apply Nat.le_0_l.
Qed.

Theorem extend p m n : m <= n -> count p m <= count p n.
Proof.
  intro h. induction h as [|n h ih].
  - apply Nat.le_refl.
  - eapply Nat.le_trans. exact ih. cbn [count]. apply Nat.le_add_r.
Qed.

Theorem hit p n : 0 < count p n <-> exists i, i < n /\ p i = true.
Proof.
  split.
  - induction n as [|n ih]; intro h.
    + inversion h.
    + destruct (p n) eqn:e.
      * exists n. split. apply Nat.lt_succ_diag_r. exact e.
      * cbn [count] in h. rewrite e in h. change (0 < count p n + 0) in h.
        rewrite Nat.add_0_r in h. destruct (ih h) as [i [hi v]].
        exists i. split. exact (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r n)). exact v.
  - intros [i [hi v]]. eapply Nat.lt_le_trans. 2: exact (extend p (S i) n hi).
    cbn [count]. rewrite v. change (0 < count p i + 1).
    rewrite Nat.add_1_r. apply Nat.lt_0_succ.
Qed.

Definition start i := if Nat.ltb i 3 then 3 * i else i + 6.
Definition width i := if Nat.ltb i 3 then 3 else 1.
Definition low i x := andb (Nat.leb (start i) x) (Nat.ltb x (start i + width i)).
Definition raw i x := if low i x then width i else 180.

Fixpoint allBelow (p : nat -> bool) (n : nat) : bool :=
  match n with 0 => true | S k => if p k then allBelow p k else false end.

Theorem each p n : allBelow p n = true -> forall i, i < n -> p i = true.
Proof.
  induction n as [|n ih]; intros h i hi.
  - inversion hi.
  - cbn [allBelow] in h. destruct (p n) eqn:e.
    + destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
      * exact (ih h i lt).
      * now rewrite eq.
    + discriminate.
Qed.

Theorem support i : i < 9 -> count (low i) 180 = width i.
Proof.
  intro hi.
  set (p := fun j => Nat.eqb (count (low j) 180) (width j)).
  assert (check : allBelow p 9 = true). { unfold p. vm_compute. reflexivity. }
  apply Nat.eqb_eq. exact (each p 9 check i hi).
Qed.

Definition early x := Nat.ltb x 9.
Definition active (small : bool) i := if small then Nat.ltb i 3 else true.
Definition filled i x := if active (early x) i then raw i x else 180.
Definition tail (v : nat -> nat) a b x := Nat.leb (v x * b) (180 * a).

Theorem dominated i (v : nat -> nat) :
  i < 9 -> (forall x, raw i x <= v x) ->
  forall a b, count (tail v a b) 180 * b <= 180 * a.
Proof.
  intros hi dom a b. set (p := tail v a b).
  destruct (Nat.leb (180 * b) (180 * a)) eqn:e.
  - apply Nat.leb_le in e. eapply Nat.le_trans. 2: exact e.
    apply Nat.mul_le_mono. apply bounded. apply Nat.le_refl.
  - assert (level : forall x, p x = true -> raw i x * b <= 180 * a).
    { intros x h. unfold p, tail in h. apply Nat.leb_le in h.
      eapply Nat.le_trans. 2: exact h.
      apply Nat.mul_le_mono. apply dom. apply Nat.le_refl. }
    assert (sub : forall x, p x = true -> low i x = true).
    { intros x h. pose proof (level x h) as le. unfold raw in le.
      destruct (low i x). reflexivity.
      apply Nat.leb_le in le. rewrite le in e. discriminate. }
    destruct (Nat.eq_dec (count p 180) 0) as [empty|nonempty].
    + rewrite empty. apply Nat.le_0_l.
    + assert (more : 0 < count p 180). { apply Nat.neq_0_lt_0. exact nonempty. }
      destruct (proj1 (hit p 180) more) as [x [_ hx]].
      pose proof (level x hx) as h. unfold raw in h. rewrite (sub x hx) in h.
      pose proof (subset p (low i) sub 180) as bound. rewrite (support i hi) in bound.
      eapply Nat.le_trans. 2: exact h.
      apply Nat.mul_le_mono. exact bound. apply Nat.le_refl.
Qed.

Theorem superUniform i a b : i < 9 ->
  count (tail (raw i) a b) 180 * b <= 180 * a /\
  count (tail (filled i) a b) 180 * b <= 180 * a.
Proof.
  intro hi. split.
  - apply (dominated i (raw i) hi). intro x. apply Nat.le_refl.
  - apply (dominated i (filled i) hi). intro x. unfold filled.
    destruct (active (early x) i). apply Nat.le_refl. unfold raw.
    destruct (low i x). 2: apply Nat.le_refl.
    unfold width. destruct (Nat.ltb i 3).
    + exact (proj1 (Nat.leb_le 3 180) eq_refl).
    + exact (proj1 (Nat.leb_le 1 180) eq_refl).
Qed.

Definition family (small : bool) := if small then 3 else 9.
Definition cut (small : bool) := if small then 3 else 1.

Theorem cardinality small : count (active small) 9 = family small.
Proof. destruct small; reflexivity. Qed.

Theorem threshold small z : z <= cut small <-> family small * z <= 9.
Proof.
  assert (h : family small * cut small = 9). { destruct small; reflexivity. }
  assert (pos : 0 < family small). { destruct small; repeat constructor. }
  rewrite <- h. apply Nat.mul_le_mono_pos_l. exact pos.
Qed.

Definition first (shrink : bool) x :=
  Nat.ltb 0 (count (fun i => Nat.leb (filled i x) (cut (andb shrink (early x)))) 9).

Theorem firstIff shrink x : first shrink x = true <->
  exists i, i < 9 /\ family (andb shrink (early x)) * filled i x <= 9.
Proof.
  unfold first. rewrite Nat.ltb_lt, hit. split.
  - intros [i [hi le]]. exists i. split. exact hi.
    apply (proj1 (threshold _ _)). apply Nat.leb_le. exact le.
  - intros [i [hi le]]. exists i. split. exact hi.
    apply Nat.leb_le. apply (proj2 (threshold _ _)). exact le.
Qed.

Theorem firstMinimum shrink x m : m < 9 ->
  (forall i, i < 9 -> filled m x <= filled i x) ->
  (first shrink x = true <-> family (andb shrink (early x)) * filled m x <= 9).
Proof.
  intros hm least. rewrite firstIff. split.
  - intros [i [hi le]]. eapply Nat.le_trans. 2: exact le.
    apply Nat.mul_le_mono. apply Nat.le_refl. exact (least i hi).
  - intro le. exists m. split. exact hm. exact le.
Qed.

Theorem changedCount : count (first true) 180 = 15.
Proof. vm_compute. reflexivity. Qed.

Theorem fixedCount : count (first false) 180 = 6.
Proof. vm_compute. reflexivity. Qed.

Theorem sizeViolation :
    180 < count (first true) 180 * 20 /\ count (first false) 180 * 20 < 180.
Proof.
  rewrite changedCount, fixedCount. split; apply Nat.ltb_lt; reflexivity.
Qed.

Theorem twoHits p n i j : i < j -> j < n -> p i = true -> p j = true -> 2 <= count p n.
Proof.
  intros sep hj left right.
  assert (before : 0 < count p j).
  { apply hit. exists i. split. exact sep. exact left. }
  eapply Nat.le_trans. 2: exact (extend p (S j) n hj).
  cbn [count]. rewrite right. change (2 <= count p j + 1).
  rewrite Nat.add_1_r. exact (le_n_S _ _ before).
Qed.

Theorem oppositeTail n i (score rev : nat -> nat) :
    i < n -> rev i < n -> rev i <> i -> score (rev i) = score i ->
    2 <= count (fun j => Nat.leb (score i) (score j)) n.
Proof.
  intros hi inside other sym.
  set (p := fun j => Nat.leb (score i) (score j)).
  assert (self : p i = true). { unfold p. apply Nat.leb_refl. }
  assert (mate : p (rev i) = true). { unfold p. rewrite sym. apply Nat.leb_refl. }
  destruct (Nat.lt_ge_cases i (rev i)) as [lt|ge].
  - exact (twoHits p n i (rev i) lt inside self mate).
  - destruct (proj1 (Nat.lt_eq_cases _ _) ge) as [lt|eq].
    + exact (twoHits p n (rev i) i lt hi mate self).
    + exfalso. exact (other eq).
Qed.

Theorem pairedFloor n : 2 <= n -> 512 <= n * 256.
Proof.
  intro lo. change (2 * 256 <= n * 256). apply Nat.mul_le_mono. exact lo. apply Nat.le_refl.
Qed.

(* Two separately tested families at the full nominal level. *)
Definition portion offset size t x :=
  Nat.ltb 0 (count (fun j => Nat.leb (filled (offset + j) x) t) size).

Definition splitFirst x := orb (portion 0 3 3 x) (portion 3 6 1 x).

Theorem sixThreshold z : z <= 1 <-> 6 * z <= 9.
Proof.
  split.
  - intro le. eapply (Nat.le_trans _ (6 * 1) _).
    + apply Nat.mul_le_mono. apply Nat.le_refl. exact le.
    + repeat constructor.
  - intro le. destruct (Nat.le_gt_cases z 1) as [small|large]. exact small.
    assert (bad : 6 * 2 <= 9).
    { eapply Nat.le_trans. 2: exact le.
      apply Nat.mul_le_mono. apply Nat.le_refl. exact large. }
    apply Nat.leb_le in bad. discriminate.
Qed.

Theorem portionIff offset size t x :
    (forall z, z <= t <-> size * z <= 9) ->
    (portion offset size t x = true <->
      exists j, j < size /\ size * filled (offset + j) x <= 9).
Proof.
  intro test. unfold portion. rewrite Nat.ltb_lt, hit. split.
  - intros [j [hj le]]. exists j. split. exact hj.
    apply (proj1 (test _)). apply Nat.leb_le. exact le.
  - intros [j [hj le]]. exists j. split. exact hj.
    apply Nat.leb_le. apply (proj2 (test _)). exact le.
Qed.

Theorem splitIff x : splitFirst x = true <->
    (exists j, j < 3 /\ 3 * filled (0 + j) x <= 9) \/
    (exists j, j < 6 /\ 6 * filled (3 + j) x <= 9).
Proof.
  pose proof (portionIff 0 3 3 x (threshold true)) as q.
  pose proof (portionIff 3 6 1 x sixThreshold) as t.
  unfold splitFirst. split.
  - intro h. destruct (portion 0 3 3 x) eqn:e.
    + left. apply q. reflexivity.
    + right. apply t. exact h.
  - intros [hq|ht].
    + rewrite (proj2 q hq). reflexivity.
    + rewrite (proj2 t ht). destruct (portion 0 3 3 x); reflexivity.
Qed.

Theorem qualityCount : count (portion 0 3 3) 180 = 9.
Proof. vm_compute. reflexivity. Qed.

Theorem timingCount : count (portion 3 6 1) 180 = 6.
Proof. vm_compute. reflexivity. Qed.

Theorem splitCount : count splitFirst 180 = 15.
Proof. vm_compute. reflexivity. Qed.

Theorem splitViolation :
    count (portion 0 3 3) 180 * 20 = 180 /\
    count (portion 3 6 1) 180 * 20 < 180 /\
    180 < count splitFirst 180 * 20.
Proof.
  rewrite qualityCount, timingCount, splitCount.
  split. reflexivity. split; apply Nat.ltb_lt; reflexivity.
Qed.

Theorem pairedFloor8000 n : 2 <= n -> 2 * (40 * 100) <= n * (40 * 100).
Proof. intro lo. apply Nat.mul_le_mono. exact lo. apply Nat.le_refl. Qed.

End Holm180.

Print Assumptions Holm180.bounded.
Print Assumptions Holm180.subset.
Print Assumptions Holm180.extend.
Print Assumptions Holm180.hit.
Print Assumptions Holm180.each.
Print Assumptions Holm180.support.
Print Assumptions Holm180.dominated.
Print Assumptions Holm180.superUniform.
Print Assumptions Holm180.cardinality.
Print Assumptions Holm180.threshold.
Print Assumptions Holm180.firstIff.
Print Assumptions Holm180.firstMinimum.
Print Assumptions Holm180.changedCount.
Print Assumptions Holm180.fixedCount.
Print Assumptions Holm180.sizeViolation.
Print Assumptions Holm180.twoHits.
Print Assumptions Holm180.oppositeTail.
Print Assumptions Holm180.pairedFloor.
Print Assumptions Holm180.sixThreshold.
Print Assumptions Holm180.portionIff.
Print Assumptions Holm180.splitIff.
Print Assumptions Holm180.qualityCount.
Print Assumptions Holm180.timingCount.
Print Assumptions Holm180.splitCount.
Print Assumptions Holm180.splitViolation.
Print Assumptions Holm180.pairedFloor8000.
