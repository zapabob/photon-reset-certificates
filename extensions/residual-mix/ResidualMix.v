(* Exact four-stream mixing before an additive write. All output numerators
   use denominator 1024. Common offsets permit signed input coordinates. *)
From Coq Require Import PeanoNat.
Module ResidualMix.

Inductive Lane := a | b | c | d.

Definition total (x : Lane -> nat) := (x a + x b) + (x c + x d).

Definition pick (w x y z : nat) i :=
  match i with a => w | b => x | c => y | d => z end.

Definition bonus i :=
  match i with
  | a => pick 1020 0 0 0
  | b => pick 0 1020 0 0
  | c => pick 0 0 1020 0
  | d => pick 0 0 0 1020
  end.

Definition entry i j := bonus i j + 1.
Definition mix (x : Lane -> nat) i := x i * 1020 + total x.
Definition put (x u : Lane -> nat) i := mix x i + u i * 1024.

Theorem positive i j : 0 < entry i j.
Proof. unfold entry. rewrite Nat.add_1_r. apply Nat.lt_0_succ. Qed.

Theorem diagonal i : entry i i = 1021.
Proof. destruct i; reflexivity. Qed.

Theorem offDiagonal i j : i <> j -> entry i j = 1.
Proof. destruct i, j; intro ne; first [ reflexivity | exact (False_rect _ (ne eq_refl)) ]. Qed.

Theorem rowSum i : total (entry i) = 1024.
Proof. destruct i; reflexivity. Qed.

Theorem columnSum j : total (fun i => entry i j) = 1024.
Proof. destruct j; reflexivity. Qed.

Theorem doubleStochastic :
    (forall i j, 0 <= entry i j) /\ (forall i, total (entry i) = 1024) /\
    (forall j, total (fun i => entry i j) = 1024).
Proof.
  split. intros i j. exact (Nat.lt_le_incl _ _ (positive i j)).
  split. exact rowSum. exact columnSum.
Qed.

Theorem shuffle w x y z : (w + x) + (y + z) = (w + y) + (x + z).
Proof.
  rewrite <- Nat.add_assoc, (Nat.add_assoc x y z), (Nat.add_comm x y).
  now rewrite <- Nat.add_assoc, Nat.add_assoc.
Qed.

Theorem timesAdd x y z : (x + y) * z = x * z + y * z.
Proof. apply Nat.mul_add_distr_r. Qed.

Theorem timesPlus x y z : x * (y + z) = x * y + x * z.
Proof. apply Nat.mul_add_distr_l. Qed.

Theorem timesAssoc x y z : (x * y) * z = x * (y * z).
Proof. symmetry. apply Nat.mul_assoc. Qed.

Theorem totalCongr x y : (forall i, x i = y i) -> total x = total y.
Proof. intro e. unfold total. now rewrite (e a), (e b), (e c), (e d). Qed.

Theorem totalPlus x y : total (fun i => x i + y i) = total x + total y.
Proof.
  unfold total. rewrite (shuffle (x a)), (shuffle (x c)). apply shuffle.
Qed.

Theorem totalScale x k : total (fun i => x i * k) = total x * k.
Proof. unfold total. now rewrite (timesAdd (x a + x b)), (timesAdd (x a)), (timesAdd (x c)). Qed.

Theorem totalConst q : total (fun _ => q) = q * 4.
Proof.
  assert (two : q * 2 = q + q). { rewrite Nat.mul_succ_r, Nat.mul_1_r. reflexivity. }
  change ((q + q) + (q + q) = q * (2 + 2)).
  now rewrite timesPlus, two.
Qed.

Theorem spike x i : total (fun j => x j * bonus i j) = x i * 1020.
Proof.
  destruct i; unfold total; cbn [bonus pick]; repeat rewrite Nat.mul_0_r;
    repeat rewrite Nat.add_0_r; repeat rewrite Nat.add_0_l; reflexivity.
Qed.

Theorem matrixRow x i : total (fun j => x j * entry i j) = mix x i.
Proof.
  transitivity (total (fun j => x j * bonus i j + x j)).
  - apply totalCongr. intro j. unfold entry. rewrite Nat.add_1_r. apply Nat.mul_succ_r.
  - rewrite (totalPlus (fun j => x j * bonus i j) x), spike. reflexivity.
Qed.

Theorem preserves x : total (mix x) = total x * 1024.
Proof.
  change (total (fun i => x i * 1020 + total x) = total x * (1020 + 4)).
  rewrite (totalPlus (fun i => x i * 1020) (fun _ => total x)), totalScale, totalConst.
  symmetry. apply timesPlus.
Qed.

Theorem consensus q i : mix (fun _ => q) i = q * 1024.
Proof.
  unfold mix. rewrite totalConst. symmetry. exact (timesPlus q 1020 4).
Qed.

Theorem translate x q i : mix (fun j => x j + q) i = mix x i + q * 1024.
Proof.
  unfold mix. rewrite timesAdd, (totalPlus x (fun _ => q)), totalConst, shuffle.
  now rewrite <- (timesPlus q 1020 4).
Qed.

Theorem monotone x y : (forall i, x i <= y i) -> forall i, mix x i <= mix y i.
Proof.
  intros le i. unfold mix. apply Nat.add_le_mono.
  - apply Nat.mul_le_mono_r. apply le.
  - unfold total. repeat apply Nat.add_le_mono; apply le.
Qed.

Theorem inRange x lo hi : (forall j, lo <= x j /\ x j <= hi) ->
    forall i, lo * 1024 <= mix x i /\ mix x i <= hi * 1024.
Proof.
  intros h i. rewrite <- (consensus lo i), <- (consensus hi i). split.
  - apply monotone. intro j. exact (proj1 (h j)).
  - apply monotone. intro j. exact (proj2 (h j)).
Qed.

Theorem ratio v : v * 1020 * 256 = v * 255 * 1024.
Proof.
  change (v * (255 * 4) * 256 = v * 255 * (4 * 256)).
  rewrite <- (timesAssoc v 255 4). apply timesAssoc.
Qed.

Theorem difference x i j :
    mix x i * 256 + x j * 255 * 1024 = mix x j * 256 + x i * 255 * 1024.
Proof.
  unfold mix. rewrite timesAdd, (timesAdd (x j * 1020)), !ratio.
  rewrite (Nat.add_comm (x i * 255 * 1024 + _)), (Nat.add_comm (x i * 255 * 1024)).
  apply Nat.add_assoc.
Qed.

Theorem contraction x i j g : x i = x j + g ->
    mix x i * 256 = mix x j * 256 + g * 255 * 1024.
Proof.
  intro gap. unfold mix. rewrite gap, (timesAdd (x j) g), <- Nat.add_assoc.
  rewrite (Nat.add_comm (g * 1020) (total x)), Nat.add_assoc.
  now rewrite timesAdd, (ratio g).
Qed.

Theorem span x i j g :
    (forall l, x j <= x l /\ x l <= x i) -> x i = x j + g ->
    (forall l, mix x j <= mix x l /\ mix x l <= mix x i) /\
    mix x i * 256 = mix x j * 256 + g * 255 * 1024.
Proof.
  intros ends gap. split.
  - intro l. destruct (ends l) as [lo hi]. unfold mix. split.
    + apply Nat.add_le_mono_r. apply Nat.mul_le_mono_r. exact lo.
    + apply Nat.add_le_mono_r. apply Nat.mul_le_mono_r. exact hi.
  - exact (contraction x i j g gap).
Qed.

Theorem putTotal x u : total (put x u) = (total x + total u) * 1024.
Proof.
  change (total (fun i => mix x i + u i * 1024) = (total x + total u) * 1024).
  now rewrite (totalPlus (mix x) (fun i => u i * 1024)), preserves, totalScale, timesAdd.
Qed.

Theorem putTranslate x u q r i :
    put (fun j => x j + q) (fun j => u j + r) i = put x u i + (q + r) * 1024.
Proof. unfold put. rewrite translate, timesAdd, (timesAdd q). apply shuffle. Qed.

Theorem putBound x u i j g h :
    x i <= x j + g -> u i <= u j + h ->
    put x u i <= put x u j + (g * 1020 + h * 1024).
Proof.
  intros xle ule. unfold put, mix. rewrite (shuffle (x j * 1020 + total x)).
  apply Nat.add_le_mono.
  - rewrite <- Nat.add_assoc, (Nat.add_comm (total x) (g * 1020)), Nat.add_assoc.
    rewrite <- timesAdd. apply Nat.add_le_mono_r. apply Nat.mul_le_mono_r. exact xle.
  - rewrite <- timesAdd. apply Nat.mul_le_mono_r. exact ule.
Qed.

Theorem injectionBreak :
    put (fun _ => 0) (pick 1 0 0 0) a = 1024 /\
    put (fun _ => 0) (pick 1 0 0 0) b = 0.
Proof. split; reflexivity. Qed.

Definition Trajectory (x u : nat -> Lane -> nat) : Prop :=
  forall t i, x (S t) i * 1024 = put (x t) (u t) i.

Theorem unitTrajectory : Trajectory (fun t _ => t) (fun _ _ => 1).
Proof.
  intros t i. change (S t * 1024 = mix (fun _ => t) i + 1 * 1024).
  rewrite <- Nat.add_1_r, timesAdd, consensus. reflexivity.
Qed.

Theorem unboundedConsensus :
    exists x u : nat -> Lane -> nat, Trajectory x u /\ (forall i, x 0 i = 0) /\
      (forall t i, u t i = 1) /\ (forall t i j, x t i = x t j) /\
      (forall limit, exists t, forall i, limit < x t i).
Proof.
  exists (fun t _ => t), (fun _ _ => 1). split. exact unitTrajectory.
  split. reflexivity. split. reflexivity. split. reflexivity.
  intro limit. exists (S limit). intro i. apply Nat.lt_succ_diag_r.
Qed.

Definition InCone (cone : nat -> nat -> Prop)
    (f : (nat -> Lane -> nat) -> nat -> Lane -> nat) : Prop :=
  forall x y t, (forall s, cone t s -> forall i, x s i = y s i) -> forall i, f x t i = f y t i.

Definition update (inject : (nat -> Lane -> nat) -> nat -> Lane -> nat)
    (x : nat -> Lane -> nat) t i := put (x t) (inject x t) i.

Theorem coneLocal (cone : nat -> nat -> Prop) inject :
    (forall t, cone t t) -> InCone cone inject -> InCone cone (update inject).
Proof.
  intros self inside x y t agree i. pose proof (agree t (self t)) as e.
  unfold update, put, mix.
  now rewrite (e i), (totalCongr _ _ e), (inside x y t agree i).
Qed.

Print Assumptions ResidualMix.positive.
Print Assumptions ResidualMix.diagonal.
Print Assumptions ResidualMix.offDiagonal.
Print Assumptions ResidualMix.rowSum.
Print Assumptions ResidualMix.columnSum.
Print Assumptions ResidualMix.doubleStochastic.
Print Assumptions ResidualMix.shuffle.
Print Assumptions ResidualMix.timesAdd.
Print Assumptions ResidualMix.timesPlus.
Print Assumptions ResidualMix.timesAssoc.
Print Assumptions ResidualMix.totalCongr.
Print Assumptions ResidualMix.totalPlus.
Print Assumptions ResidualMix.totalScale.
Print Assumptions ResidualMix.totalConst.
Print Assumptions ResidualMix.spike.
Print Assumptions ResidualMix.matrixRow.
Print Assumptions ResidualMix.preserves.
Print Assumptions ResidualMix.consensus.
Print Assumptions ResidualMix.translate.
Print Assumptions ResidualMix.monotone.
Print Assumptions ResidualMix.inRange.
Print Assumptions ResidualMix.ratio.
Print Assumptions ResidualMix.difference.
Print Assumptions ResidualMix.contraction.
Print Assumptions ResidualMix.span.
Print Assumptions ResidualMix.putTotal.
Print Assumptions ResidualMix.putTranslate.
Print Assumptions ResidualMix.putBound.
Print Assumptions ResidualMix.injectionBreak.
Print Assumptions ResidualMix.unitTrajectory.
Print Assumptions ResidualMix.unboundedConsensus.
Print Assumptions ResidualMix.coneLocal.
End ResidualMix.
