(* Exact 0/1 score optimization over a finite list, in natural units.
   One Boolean per item records the chosen GPU subset. Its complement
   must fit in RAM for the last theorem. GPU kernels, timing and the
   representation used by a deployed optimizer are outside this model. *)
From Coq Require Import List PeanoNat.
Import ListNotations.
Module Placement.

Record item := { size : nat; gain : nat }.

Inductive pick : list item -> list bool -> nat -> nat -> Prop :=
| nil_pick : pick [] [] 0 0
| skip : forall xs bs w p i, pick xs bs w p ->
    pick (i :: xs) (false :: bs) w p
| take : forall xs bs w p i, pick xs bs w p ->
    pick (i :: xs) (true :: bs) (w + size i) (p + gain i).

Fixpoint dp (xs : list item) (cap : nat) :=
  match xs with
  | [] => 0
  | i :: ys =>
    if size i <=? cap
    then Nat.max (dp ys cap) (dp ys (cap - size i) + gain i)
    else dp ys cap
  end.

Theorem restore a b : b <= a -> a - b + b = a.
Proof. exact (Nat.sub_add _ _). Qed.

Theorem cancel a b c : a + b <= c + b -> a <= c.
Proof. exact (proj2 (Nat.add_le_mono_r _ _ _)). Qed.

Theorem add_fits a b c : b <= c -> a <= c - b -> a + b <= c.
Proof.
  intros small fit. apply (proj1 (Nat.add_le_mono_r _ _ b)) in fit.
  rewrite (restore _ _ small) in fit. exact fit.
Qed.

Theorem split_fits a b c : a + b <= c -> b <= c /\ a <= c - b.
Proof.
  intro fit. assert (small : b <= c).
  { exact (Nat.le_trans _ _ _ (Nat.le_add_l _ _) fit). }
  split. exact small. apply cancel with b. now rewrite (restore _ _ small).
Qed.

Theorem better_spec a b : a <= Nat.max a b /\ b <= Nat.max a b /\
    (Nat.max a b = a \/ Nat.max a b = b).
Proof.
  split. apply Nat.le_max_l. split. apply Nat.le_max_r.
  destruct (Nat.le_ge_cases a b) as [ab|ba].
  - right. exact (Nat.max_r _ _ ab).
  - left. exact (Nat.max_l _ _ ba).
Qed.

Theorem dp_bound xs bs w p cap :
    pick xs bs w p -> w <= cap -> p <= dp xs cap.
Proof.
  intro pick0. revert cap. induction pick0 as
    [|ys bits u v i r ih |ys bits u v i r ih]; intros cap fit.
  - exact (le_n _).
  - cbn [dp]. destruct (size i <=? cap).
    + exact (Nat.le_trans _ _ _ (ih cap fit) (Nat.le_max_l _ _)).
    + exact (ih cap fit).
  - cbn [dp]. destruct (split_fits _ _ _ fit) as [ok tail].
    rewrite (proj2 (Nat.leb_le _ _) ok).
    eapply Nat.le_trans.
    + exact (proj1 (Nat.add_le_mono_r _ _ (gain i)) (ih _ tail)).
    + apply Nat.le_max_r.
Qed.

Theorem dp_attained xs cap :
    exists bs w, pick xs bs w (dp xs cap) /\ w <= cap.
Proof.
  revert cap. induction xs as [|i ys ih]; intro cap.
  - exists [], 0. split. exact nil_pick. exact (Nat.le_0_l _).
  - destruct (ih cap) as [bs [w [pick0 fit]]]. cbn [dp].
    destruct (size i <=? cap) eqn:test.
    + apply Nat.leb_le in test.
      destruct (better_spec (dp ys cap) (dp ys (cap - size i) + gain i))
        as [_ [_ [left|right]]].
      * rewrite left. exists (false :: bs), w. split. now apply skip. exact fit.
      * destruct (ih (cap - size i)) as [bits [u [sub room]]].
        rewrite right. exists (true :: bits), (u + size i). split.
        -- now apply take.
        -- exact (add_fits _ _ _ test room).
    + exists (false :: bs), w. split. now apply skip. exact fit.
Qed.

Theorem dp_exact xs cap :
    (exists bs w, pick xs bs w (dp xs cap) /\ w <= cap) /\
    forall bs w p, pick xs bs w p -> w <= cap -> p <= dp xs cap.
Proof. split. apply dp_attained. intros. eapply dp_bound; eassumption. Qed.

Inductive tier := GPU | RAM | File.
(* The indices record GPU size, RAM size, GPU gain and RAM gain. *)
Inductive place : list item -> list tier -> nat -> nat -> nat -> nat -> Prop :=
| nil_place : place [] [] 0 0 0 0
| gpu : forall xs ts g r v u i, place xs ts g r v u ->
    place (i :: xs) (GPU :: ts) (g + size i) r (v + gain i) u
| ram : forall xs ts g r v u i, place xs ts g r v u ->
    place (i :: xs) (RAM :: ts) g (r + size i) v (u + gain i)
| file : forall xs ts g r v u i, place xs ts g r v u ->
    place (i :: xs) (File :: ts) g r v u.

Definition total (f : item -> nat) xs := fold_right (fun i a => a + f i) 0 xs.
Definition complete (bs : list bool) := map (fun b : bool => if b then GPU else RAM) bs.

Theorem complement xs bs w p : pick xs bs w p ->
    exists r u, place xs (complete bs) w r p u /\
      w + r = total size xs /\ p + u = total gain xs.
Proof.
  intro pick0. induction pick0 as [|ys bits g v i _ ih |ys bits g v i _ ih].
  - exists 0, 0. split. exact nil_place. split; reflexivity.
  - destruct ih as [r [u [layout [sizes gains]]]].
    exists (r + size i), (u + gain i). split. now apply ram.
    split. now rewrite Nat.add_assoc, sizes. now rewrite Nat.add_assoc, gains.
  - destruct ih as [r [u [layout [sizes gains]]]].
    exists r, u. split. now apply gpu. split.
    + rewrite <- Nat.add_assoc, (Nat.add_comm (size i) r), Nat.add_assoc, sizes.
      reflexivity.
    + rewrite <- Nat.add_assoc, (Nat.add_comm (gain i) u), Nat.add_assoc, gains.
      reflexivity.
Qed.

Theorem project xs ts g r v u : place xs ts g r v u ->
    (exists mask, pick xs mask g v) /\ v + u <= total gain xs.
Proof.
  intro layout. induction layout as [|ys ts g r v u i _ ih
    |ys ts g r v u i _ ih |ys ts g r v u i _ ih].
  - split. exists []. exact nil_pick. exact (le_n _).
  - destruct ih as [[bits sub] bound]. split.
    + exists (true :: bits). now apply take.
    + rewrite <- Nat.add_assoc, (Nat.add_comm (gain i) u), Nat.add_assoc.
      exact (proj1 (Nat.add_le_mono_r _ _ (gain i)) bound).
  - destruct ih as [[bits sub] bound]. split.
    + exists (false :: bits). now apply skip.
    + rewrite Nat.add_assoc. exact (proj1 (Nat.add_le_mono_r _ _ (gain i)) bound).
  - destruct ih as [[bits sub] bound]. split.
    + exists (false :: bits). now apply skip.
    + exact (Nat.le_trans _ _ _ bound (Nat.le_add_r _ (gain i))).
Qed.

Definition score H F v u := (H + F) * v + H * u.

Theorem distribute a b c : (a+b)*c = a*c + b*c.
Proof. apply Nat.mul_add_distr_r. Qed.

Theorem decompose H F v u : score H F v u = H * (v+u) + F * v.
Proof.
  unfold score. rewrite distribute, Nat.mul_add_distr_l.
  rewrite <- Nat.add_assoc, (Nat.add_comm (F*v) (H*u)), Nat.add_assoc.
  reflexivity.
Qed.

Theorem scale k a b : a <= b -> k*a <= k*b.
Proof. apply Nat.mul_le_mono_l. Qed.

Theorem two_tier_optimal xs bs w cap H F ramCap :
  pick xs bs w (dp xs cap) -> w <= cap -> total size xs <= w + ramCap ->
  exists r u, place xs (complete bs) w r (dp xs cap) u /\ w <= cap /\ r <= ramCap /\
    score H F (dp xs cap) u = H * total gain xs + F * dp xs cap /\
    forall ts g t v y, place xs ts g t v y -> g <= cap -> t <= ramCap ->
       score H F v y <= score H F (dp xs cap) u.
Proof.
  intros winner fit room.
  destruct (complement _ _ _ _ winner) as [r [u [layout [sizes gains]]]].
  rewrite <- sizes in room. apply (proj2 (Nat.add_le_mono_l _ _ w)) in room.
  assert (exact_score : score H F (dp xs cap) u = H * total gain xs + F * dp xs cap).
  { now rewrite decompose, gains. }
  exists r, u. split. exact layout. split. exact fit. split. exact room.
  split. exact exact_score.
  intros ts g t v y alt gpuFits _.
  destruct (project _ _ _ _ _ _ alt) as [[bits sub] bound].
  rewrite exact_score, decompose. apply Nat.add_le_mono.
  - exact (scale _ _ _ bound).
  - exact (scale _ _ _ (dp_bound _ _ _ _ _ sub gpuFits)).
Qed.

End Placement.

Print Assumptions Placement.restore.
Print Assumptions Placement.cancel.
Print Assumptions Placement.add_fits.
Print Assumptions Placement.split_fits.
Print Assumptions Placement.better_spec.
Print Assumptions Placement.dp_bound.
Print Assumptions Placement.dp_attained.
Print Assumptions Placement.dp_exact.
Print Assumptions Placement.complement.
Print Assumptions Placement.project.
Print Assumptions Placement.distribute.
Print Assumptions Placement.decompose.
Print Assumptions Placement.scale.
Print Assumptions Placement.two_tier_optimal.
