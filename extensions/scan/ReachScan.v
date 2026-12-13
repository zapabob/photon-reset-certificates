(* Row k+1 is decision k. Code 0 is free, and S i pays for reset i.
   Each visited position costs one probe, including the safe diagonal.
   Checking the suffix promise itself is outside this count. *)
From Coq Require Import PeanoNat Bool.

Module ReachScan.

Fixpoint K (A : nat -> nat -> bool) (k i : nat) : Prop :=
  match k with
  | 0 => i = 0
  | S n => (K A n i \/ i = S n) /\ A (S n) i = true
  end.

Definition Safe (A : nat -> nat -> bool) : Prop :=
  forall k, A (S k) (S k) = true.

Definition Suffix (P : nat -> Prop) (m h : nat) : Prop :=
  m <= h /\ forall i, P i <-> m <= i /\ i <= h.

Definition NoHoles (row : nat -> bool) (j h : nat) : Prop :=
  forall i, j <= i -> i <= h -> row i = true.

Fixpoint scan (row : nat -> bool) (lo fuel : nat) {struct fuel} : nat * nat :=
  match fuel with
  | 0 => if row lo then (lo, 1) else (S lo, 1)
  | S n =>
      if row lo then (lo, 1)
      else let p := scan row (S lo) n in (fst p, S (snd p))
  end.

Definition step (row : nat -> bool) (lo h : nat) : nat * nat :=
  scan row lo (h - lo).

Fixpoint walk (A : nat -> nat -> bool) (n : nat) : nat * nat :=
  match n with
  | 0 => (0, 0)
  | S k =>
      let p := walk A k in
      let q := step (A (S k)) (fst p) (S k) in
      (fst q, snd p + snd q)
  end.

Theorem scanSpec (row : nat -> bool) (lo fuel : nat) :
  row (lo + fuel) = true ->
  let p := scan row lo fuel in
  lo <= fst p /\ fst p <= lo + fuel /\ row (fst p) = true /\
  (forall i, lo <= i -> i < fst p -> row i = false) /\
  lo + snd p = fst p + 1.
Proof.
  revert lo. induction fuel as [|fuel ih]; intros lo safe.
  - rewrite Nat.add_0_r in safe |- *.
    cbn [scan]. rewrite safe. cbn.
    repeat split; try assumption; try apply Nat.le_refl.
    intros i le lt. exact (False_rect _ (Nat.lt_irrefl lo (Nat.le_lt_trans _ _ _ le lt))).
  - cbn [scan]. destruct (row lo) eqn:e.
    + cbn. repeat split; try assumption; try apply Nat.le_refl; try apply Nat.le_add_r.
      intros i le lt. exact (False_rect _ (Nat.lt_irrefl lo (Nat.le_lt_trans _ _ _ le lt))).
    + rewrite Nat.add_succ_r in safe |- *.
      specialize (ih (S lo) safe).
      destruct ih as [start [finish [pass [earlier count]]]].
      cbn [fst snd].
      split. { exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r lo) start). }
      split. exact finish. split. exact pass. split.
      * intros i le lt. apply Nat.lt_eq_cases in le. destruct le as [gt|eq].
        -- exact (earlier i gt lt).
        -- now subst i.
      * rewrite Nat.add_succ_r. exact count.
Qed.

Theorem candidates (A : nat -> nat -> bool) (k m : nat) :
  Suffix (K A k) m k ->
  forall i, K A (S k) i <-> (m <= i /\ i <= S k) /\ A (S k) i = true.
Proof.
  intros [bound interval] i. cbn [K]. rewrite (interval i). split.
  - intros [[[lo hi]|eq] yes].
    + exact (conj (conj lo (Nat.le_trans _ _ _ hi (Nat.le_succ_diag_r k))) yes).
    + subst i. exact (conj (conj (Nat.le_trans _ _ _ bound (Nat.le_succ_diag_r k))
                                (Nat.le_refl _)) yes).
  - intros [[lo hi] yes]. split; [|exact yes].
    apply Nat.lt_eq_cases in hi. destruct hi as [lt|eq].
    + left. split. exact lo. now apply Nat.lt_succ_r.
    + right. exact eq.
Qed.

Theorem stepMin (A : nat -> nat -> bool) (safe : Safe A) (k m : nat) :
  Suffix (K A k) m k ->
  let j := fst (step (A (S k)) m (S k)) in
  K A (S k) j /\ forall i, K A (S k) i -> j <= i.
Proof.
  intros prev j.
  pose proof (Nat.le_trans _ _ _ (proj1 prev) (Nat.le_succ_diag_r k)) as bound.
  assert (endpt : m + (S k - m) = S k).
  { rewrite Nat.add_comm. now apply Nat.sub_add. }
  assert (ok : A (S k) (m + (S k - m)) = true) by (rewrite endpt; apply safe).
  destruct (scanSpec _ _ _ ok) as [lo [hi [yes [earlier _]]]].
  rewrite endpt in hi.
  split.
  - apply (candidates A k m prev j). exact (conj (conj lo hi) yes).
  - intros i member. apply (candidates A k m prev i) in member.
    destruct member as [[lb _] pass].
    destruct (Nat.le_gt_cases j i) as [le|lt]. exact le.
    rewrite (earlier i lb lt) in pass. discriminate.
Qed.

Theorem suffixIff (A : nat -> nat -> bool) (safe : Safe A) (k m : nat) :
  Suffix (K A k) m k ->
  let j := fst (step (A (S k)) m (S k)) in
  Suffix (K A (S k)) j (S k) <-> NoHoles (A (S k)) j (S k).
Proof.
  intros prev j.
  destruct (stepMin A safe k m prev) as [hit least].
  pose proof (proj1 (candidates A k m prev j) hit) as [[lo hi] _].
  split.
  - intros [_ suffix] i low high.
    pose proof (proj2 (suffix i) (conj low high)) as member.
    exact (proj2 (proj1 (candidates A k m prev i) member)).
  - intro all. split. exact hi. intro i. split.
    + intro member. split. exact (least i member).
      exact (proj2 (proj1 (proj1 (candidates A k m prev i) member))).
    + intros [low high]. apply (candidates A k m prev i).
      exact (conj (conj (Nat.le_trans _ _ _ lo low) high) (all i low high)).
Qed.

Theorem walkBound (A : nat -> nat -> bool) (safe : Safe A) (n : nat) :
  (forall k, k <= n -> exists m, Suffix (K A k) m k) ->
  Suffix (K A n) (fst (walk A n)) n /\
  snd (walk A n) = n + fst (walk A n) /\ snd (walk A n) <= n + n.
Proof.
  induction n as [|n ih]; intro promise.
  - cbn [walk fst snd K]. split.
    + split. apply Nat.le_refl. intro i. cbn [K]. split.
      * intro eq. subst i. split; apply Nat.le_refl.
      * intros [lo hi]. exact (Nat.le_antisymm _ _ hi lo).
    + split. reflexivity. apply Nat.le_refl.
  - specialize (ih (fun k le => promise k (Nat.le_trans _ _ _ le (Nat.le_succ_diag_r n)))).
    destruct ih as [prev [count _]].
    pose proof (Nat.le_trans _ _ _ (proj1 prev) (Nat.le_succ_diag_r n)) as bound.
    assert (ok : A (S n) (fst (walk A n) + (S n - fst (walk A n))) = true).
    { rewrite Nat.add_comm, Nat.sub_add by exact bound. apply safe. }
    destruct (scanSpec _ _ _ ok) as [_ [_ [_ [_ cost]]]].
    destruct (stepMin _ safe _ _ prev) as [hit least].
    destruct (promise (S n) (Nat.le_refl _)) as [m [lower suffix]].
    pose proof (proj1 (suffix _) hit) as [lo _].
    pose proof (least m (proj2 (suffix m) (conj (Nat.le_refl _) lower))) as upper.
    pose proof (Nat.le_antisymm _ _ lo upper) as eq.
    cbn [walk fst snd]. split.
    + rewrite <- eq. exact (conj lower suffix).
    + unfold step. rewrite count, <- Nat.add_assoc, cost.
      rewrite Nat.add_1_r, Nat.add_succ_r. split. reflexivity.
      apply le_n_S. apply Nat.add_le_mono_l. rewrite eq in lower. exact lower.
Qed.

End ReachScan.

Print Assumptions ReachScan.scanSpec.
Print Assumptions ReachScan.candidates.
Print Assumptions ReachScan.stepMin.
Print Assumptions ReachScan.suffixIff.
Print Assumptions ReachScan.walkBound.
