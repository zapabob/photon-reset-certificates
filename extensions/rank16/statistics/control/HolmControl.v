(* Strong control for a fixed finite Holm family with arbitrary missing values. *)
From Coq Require Import PeanoNat.
Module HolmControl.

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

Theorem subsetOn p q n : (forall i, i < n -> p i = true -> q i = true) ->
    count p n <= count q n.
Proof.
  induction n as [|n ih]; intro h.
  - apply Nat.le_refl.
  - cbn [count]. apply Nat.add_le_mono.
    + apply ih. intros i hi. apply h. apply Nat.lt_lt_succ_r. exact hi.
    + destruct (p n) eqn:e.
      * rewrite (h n (Nat.lt_succ_diag_r n) e). apply Nat.le_refl.
      * apply Nat.le_0_l.
Qed.

Theorem minimumOn p (score : nat -> nat) n : 0 < count p n ->
    exists j, j < n /\ p j = true /\ (forall i, i < n -> p i = true -> score j <= score i).
Proof.
  induction n as [|n ih]; intro pos.
  - inversion pos.
  - destruct (Nat.eq_dec (count p n) 0) as [empty|nonzero].
    + assert (e : p n = true).
      { destruct (p n) eqn:e. reflexivity. cbn [count] in pos.
        rewrite e, empty in pos. inversion pos. }
      exists n. split. apply Nat.lt_succ_diag_r. split. exact e.
      intros i hi pi. destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
      * assert (more : 0 < count p n). { apply hit. exists i. now split. }
        rewrite empty in more. inversion more.
      * rewrite eq. apply Nat.le_refl.
    + destruct (ih (proj1 (Nat.neq_0_lt_0 _) nonzero)) as [j [hj [pj best]]].
      destruct (Nat.le_gt_cases (score j) (score n)) as [le|gt].
      * exists j. split. apply Nat.lt_lt_succ_r. exact hj. split. exact pj.
        intros i hi pi. destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
        -- exact (best i lt pi).
        -- rewrite eq. exact le.
      * destruct (p n) eqn:e.
        -- exists n. split. apply Nat.lt_succ_diag_r. split. exact e.
           intros i hi pi. destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
           ++ eapply Nat.le_trans. 2: exact (best i lt pi). apply Nat.lt_le_incl. exact gt.
           ++ rewrite eq. apply Nat.le_refl.
        -- exists j. split. apply Nat.lt_lt_succ_r. exact hj. split. exact pj.
           intros i hi pi. destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
           ++ exact (best i lt pi).
           ++ rewrite eq, e in pi. discriminate.
Qed.

Fixpoint total (f : nat -> nat) (m : nat) : nat :=
  match m with 0 => 0 | S j => total f j + f j end.

Theorem addColumn p m n :
    total (fun i => count (p i) (S n)) m =
    total (fun i => count (p i) n) m + count (fun i => p i n) m.
Proof.
  induction m as [|m ih].
  - reflexivity.
  - cbn [total]. rewrite ih. cbn [count].
    rewrite <- Nat.add_assoc. rewrite (Nat.add_assoc (count _ m)).
    rewrite (Nat.add_comm (count _ m) (count _ n)).
    now rewrite <- Nat.add_assoc, Nat.add_assoc.
Qed.

Theorem unionBound p q m n :
    (forall x, x < n -> q x = true -> exists i, i < m /\ p i x = true) ->
    count q n <= total (fun i => count (p i) n) m.
Proof.
  induction n as [|n ih]; intro cover.
  - apply Nat.le_0_l.
  - rewrite addColumn. cbn [count]. apply Nat.add_le_mono.
    + apply ih. intros x hx. apply cover. apply Nat.lt_lt_succ_r. exact hx.
    + destruct (q n) eqn:e.
      * apply (proj2 (hit _ _)). exact (cover n (Nat.lt_succ_diag_r _) e).
      * apply Nat.le_0_l.
Qed.

Theorem sumBits f p m : (forall i, i < m -> f i <= bit (p i)) ->
    total f m <= count p m.
Proof.
  induction m as [|m ih]; intro h.
  - apply Nat.le_refl.
  - cbn [total count]. apply Nat.add_le_mono.
    + apply ih. intros i hi. apply h. apply Nat.lt_lt_succ_r. exact hi.
    + apply h. apply Nat.lt_succ_diag_r.
Qed.

Theorem atMostOne p target n enabled :
    (forall i, p i = true -> i = target /\ enabled = true) ->
    count p n <= bit enabled.
Proof.
  intro h. induction n as [|n ih].
  - apply Nat.le_0_l.
  - cbn [count]. destruct (p n) eqn:e.
    + destruct (h n e) as [eq ok].
      assert (empty : count p n = 0).
      { destruct (Nat.eq_dec (count p n) 0) as [empty|nonzero]. exact empty.
        destruct (proj1 (hit p n) (proj1 (Nat.neq_0_lt_0 _) nonzero)) as [i [lt pi]].
        destruct (h i pi) as [eqi _]. rewrite eq, eqi in lt.
        exact (False_rect _ (Nat.lt_irrefl _ lt)). }
      rewrite empty, ok. apply Nat.le_refl.
    + change (count p n + 0 <= bit enabled). rewrite Nat.add_0_r. exact ih.
Qed.

Theorem rankedCount truth order m :
    (forall i, i < m -> exists j, j < m /\ order j = i) ->
    count truth m <= count (fun j => truth (order j)) m.
Proof.
  intro onto. set (p := fun j i => if truth (order j) then Nat.eqb i (order j) else false).
  eapply Nat.le_trans.
  - apply (unionBound p truth m m). intros i hi ok.
    destruct (onto i hi) as [j [hj eq]]. exists j. split. exact hj.
    unfold p. rewrite eq, ok. apply Nat.eqb_refl.
  - apply sumBits. intros j _.
    apply (atMostOne _ (order j)). intros i pi. unfold p in pi.
    destruct (truth (order j)) eqn:e. split. apply Nat.eqb_eq. exact pi.
    reflexivity. discriminate.
Qed.

Theorem subLower a b c : a + b <= c -> a <= c - b.
Proof.
  revert c. induction b as [|b ih]; intros c h.
  - rewrite Nat.add_0_r in h. now rewrite Nat.sub_0_r.
  - rewrite Nat.add_succ_r in h. destruct c as [|c]. inversion h.
    cbn [Nat.sub]. apply ih. exact (le_S_n _ _ h).
Qed.

Theorem timesAdd a b c : (a + b) * c = a * c + b * c.
Proof. apply Nat.mul_add_distr_r. Qed.

Theorem timesAssoc a b c : (a * b) * c = a * (b * c).
Proof. symmetry. apply Nat.mul_assoc. Qed.

Theorem suffix p r m : r <= m -> count p r = 0 -> count p m <= m - r.
Proof.
  intros le empty. apply subLower. induction le as [|m le ih].
  - rewrite empty. apply Nat.le_refl.
  - cbn [count]. rewrite <- Nat.add_assoc.
    rewrite (Nat.add_comm (bit _) r), Nat.add_assoc.
    replace (S m) with (m + 1) by apply Nat.add_1_r. apply Nat.add_le_mono. exact ih.
    destruct (p m). apply Nat.le_refl. apply Nat.le_0_l.
Qed.

Theorem firstTrue truth order m r :
    (forall i, i < m -> exists j, j < m /\ order j = i) ->
    r < m -> truth (order r) = true ->
    exists j, j <= r /\ truth (order j) = true /\
      count (fun i => truth (order i)) j = 0 /\ count truth m <= m - j.
Proof.
  intros onto hr ok. set (p := fun i => truth (order i)).
  assert (pos : 0 < count p (S r)).
  { apply hit. exists r. split. apply Nat.lt_succ_diag_r. exact ok. }
  destruct (minimumOn p (fun i => i) _ pos) as [j [hj [pj best]]].
  assert (empty : count p j = 0).
  { destruct (Nat.eq_dec (count p j) 0) as [empty|nonzero]. exact empty.
    destruct (proj1 (hit p j) (proj1 (Nat.neq_0_lt_0 _) nonzero)) as [i [hi pi]].
    exact (False_rect _ (proj1 (Nat.le_ngt _ _) (best i (Nat.lt_trans _ _ _ hi hj) pi) hi)). }
  exists j. split. exact (le_S_n _ _ hj). split. exact pj. split. exact empty.
  eapply Nat.le_trans. exact (rankedCount truth order m onto).
  apply (suffix p j m). exact (Nat.le_trans _ _ _ (le_S_n _ _ hj) (Nat.lt_le_incl _ _ hr)).
  exact empty.
Qed.

Record Ranked (m : nat) (score order : nat -> nat) : Prop := {
  inside : forall j, j < m -> order j < m;
  onto : forall i, i < m -> exists j, j < m /\ order j = i;
  sorted : forall i j, i <= j -> j < m -> score (order i) <= score (order j)
}.

Fixpoint through (p : nat -> bool) (r : nat) : bool :=
  match r with 0 => true | S j => if p j then through p j else false end.

Theorem throughIff p r : through p r = true <-> forall j, j < r -> p j = true.
Proof.
  induction r as [|r ih].
  - split. intros _ j hj. inversion hj. intros _. reflexivity.
  - split.
    + intros done j hj. cbn [through] in done. destruct (p r) eqn:e.
      * destruct (proj1 (Nat.lt_eq_cases j r) (le_S_n _ _ hj)) as [lt|eq].
        -- exact (proj1 ih done j lt).
        -- now rewrite eq.
      * discriminate.
    + intro all. cbn [through]. rewrite (all r (Nat.lt_succ_diag_r _)).
      apply ih. intros j hj. apply all. apply Nat.lt_lt_succ_r. exact hj.
Qed.

Definition comparison m d (score order : nat -> nat) j :=
  Nat.leb (score (order j) * (20 * (m - j))) d.

Definition bad m d (truth : nat -> bool) (score order : nat -> nat) :=
  Nat.ltb 0 (count (fun r => if truth (order r) then
      through (comparison m d score order) (S r) else false) m).

Theorem badIff m d truth score order :
    bad m d truth score order = true <->
    exists r, r < m /\ truth (order r) = true /\
      (forall j, j <= r -> score (order j) * (20 * (m - j)) <= d).
Proof.
  unfold bad. rewrite Nat.ltb_lt, hit. split.
  - intros [r [hr pass]]. destruct (truth (order r)) eqn:e. 2: discriminate.
    exists r. split. exact hr. split. exact e.
    intros j hj. apply Nat.leb_le.
    exact (proj1 (throughIff _ (S r)) pass j (le_n_S _ _ hj)).
  - intros [r [hr [e passes]]]. exists r. split. exact hr.
    rewrite e. apply throughIff. intros j hj.
    unfold comparison. apply Nat.leb_le. exact (passes j (le_S_n _ _ hj)).
Qed.

Theorem firstThreshold m d truth score order :
    Ranked m score order -> bad m d truth score order = true ->
    exists i, i < m /\ truth i = true /\ score i * (20 * count truth m) <= d.
Proof.
  intros [range surj _] err.
  destruct (proj1 (badIff m d truth score order) err) as [r [hr [ok passes]]].
  destruct (firstTrue truth order m r surj hr ok) as [j [hj [pj [_ left]]]].
  exists (order j). split. apply range. exact (Nat.le_lt_trans _ _ _ hj hr).
  split. exact pj. eapply Nat.le_trans. 2: exact (passes j hj).
  apply Nat.mul_le_mono_l. apply Nat.mul_le_mono_l. exact left.
Qed.

Definition tail d (v : nat -> nat) a b x := Nat.leb (v x * b) (d * a).

Definition UniformP n d (v : nat -> nat) : Prop :=
  forall a b, 0 < b -> count (tail d v a b) n * b <= n * a.

Definition fill d (raw : nat -> nat -> nat) (missing : nat -> nat -> bool) i x :=
  if missing i x then d else raw i x.

Theorem fillValid n d raw missing i :
    (forall x, x < n -> raw i x <= d) -> UniformP n d (raw i) ->
    UniformP n d (fill d raw missing i).
Proof.
  intros range valid a b pos. eapply Nat.le_trans. 2: exact (valid a b pos).
  apply Nat.mul_le_mono_r. apply subsetOn. intros x hx ok.
  unfold tail in *. apply Nat.leb_le in ok. apply Nat.leb_le.
  eapply Nat.le_trans. 2: exact ok. apply Nat.mul_le_mono_r.
  unfold fill. destruct (missing i x).
  - exact (range x hx).
  - apply Nat.le_refl.
Qed.

Theorem scaledSum f truth m n b :
    (forall i, i < m -> f i * b <= bit (truth i) * n) ->
    total f m * b <= count truth m * n.
Proof.
  induction m as [|m ih]; intro h.
  - apply Nat.le_refl.
  - cbn [count total]. rewrite !timesAdd. apply Nat.add_le_mono.
    + apply ih. intros i hi. apply h. apply Nat.lt_lt_succ_r. exact hi.
    + apply h. apply Nat.lt_succ_diag_r.
Qed.

Definition qualifies k d (truth : nat -> bool) (v : nat -> nat -> nat) i x :=
  if truth i then Nat.leb (v i x * (20 * k)) d else false.

Theorem marginal n d k truth v i :
    0 < k -> (truth i = true -> UniformP n d (v i)) ->
    count (qualifies k d truth v i) n * (20 * k) <= bit (truth i) * n.
Proof.
  intros pos valid. destruct (truth i) eqn:e.
  - assert (hb : 0 < 20 * k). { apply Nat.mul_pos_pos. apply Nat.lt_0_succ. exact pos. }
    pose proof (valid eq_refl 1 (20 * k) hb) as le.
    rewrite Nat.mul_1_r in le. change (count (qualifies k d truth v i) n * (20 * k) <= 1 * n).
    rewrite Nat.mul_1_l. eapply Nat.le_trans. 2: exact le.
    apply Nat.mul_le_mono_r. apply subsetOn. intros x _ ok.
    unfold qualifies in ok. rewrite e in ok. unfold tail. now rewrite Nat.mul_1_r.
  - assert (empty : count (qualifies k d truth v i) n = 0).
    { destruct (Nat.eq_dec (count (qualifies k d truth v i) n) 0) as [empty|nz].
      exact empty. destruct (proj1 (hit _ n) (proj1 (Nat.neq_0_lt_0 _) nz)) as [x [_ hx]].
      unfold qualifies in hx. rewrite e in hx. discriminate. }
    rewrite empty. apply Nat.le_0_l.
Qed.

Definition errorEvent m d truth (v order : nat -> nat -> nat) x :=
  bad m d truth (fun i => v i x) (order x).

Theorem strong m n d truth raw order missing :
    0 < n -> 0 < d -> 0 < count truth m ->
    (forall i, i < m -> forall x, x < n -> raw i x <= d) ->
    (forall i, i < m -> truth i = true -> UniformP n d (raw i)) ->
    (forall x, x < n -> Ranked m (fun i => fill d raw missing i x) (order x)) ->
    count (errorEvent m d truth (fill d raw missing) order) n * 20 <= n.
Proof.
  intros _ _ pos range valid ranked.
  set (v := fill d raw missing). set (k := count truth m).
  set (p := qualifies k d truth v). set (q := errorEvent m d truth v order).
  assert (cover : forall x, x < n -> q x = true -> exists i, i < m /\ p i x = true).
  { intros x hx err.
    destruct (firstThreshold m d truth _ _ (ranked x hx) err) as [i [hi [ok small]]].
    exists i. split. exact hi. unfold p, qualifies. rewrite ok. apply Nat.leb_le. exact small. }
  assert (one : forall i, i < m -> count (p i) n * (20 * k) <= bit (truth i) * n).
  { intros i hi. apply (marginal n d k truth v i pos). intro ok.
    exact (fillValid n d raw missing i (range i hi) (valid i hi ok)). }
  assert (all : count q n * (20 * k) <= k * n).
  { eapply Nat.le_trans. 2: exact (scaledSum (fun i => count (p i) n) truth m n _ one).
    apply Nat.mul_le_mono_r. exact (unionBound p q m n cover). }
  rewrite <- timesAssoc, (Nat.mul_comm k n) in all.
  exact (proj2 (Nat.mul_le_mono_pos_r _ _ k pos) all).
Qed.

Definition rank n (score : nat -> nat) x :=
  count (fun y => Nat.leb (score x) (score y)) n.

Theorem rankValid n score : UniformP n n (rank n score).
Proof.
  intros a b _. set (p := tail n (rank n score) a b).
  destruct (Nat.eq_dec (count p n) 0) as [zero|nz].
  - rewrite zero. apply Nat.le_0_l.
  - destruct (minimumOn p score n (proj1 (Nat.neq_0_lt_0 _) nz)) as [j [_ [pj best]]].
    unfold p, tail in pj. apply Nat.leb_le in pj.
    eapply Nat.le_trans. 2: exact pj. apply Nat.mul_le_mono_r.
    unfold rank. apply subsetOn. intros x hx px. apply Nat.leb_le.
    exact (best x hx px).
Qed.

Theorem strongRanks m n truth scores order missing :
    0 < n -> 0 < count truth m ->
    (forall x, x < n ->
      Ranked m (fun i => fill n (fun j => rank n (scores j)) missing i x) (order x)) ->
    count (errorEvent m n truth (fill n (fun j => rank n (scores j)) missing) order) n * 20 <= n.
Proof.
  intros atoms pos ranked. apply (strong m n n truth (fun j => rank n (scores j)) order missing atoms atoms pos).
  - intros i _ x _. apply bounded.
  - intros i _ _. apply rankValid.
  - exact ranked.
Qed.

Theorem noTrue m d truth score order :
    count truth m = 0 -> (forall j, j < m -> order j < m) ->
    bad m d truth score order = false.
Proof.
  intros empty range. destruct (bad m d truth score order) eqn:e.
  - destruct (proj1 (badIff m d truth score order) e) as [r [hr [ok _]]].
    assert (pos : 0 < count truth m).
    { apply hit. exists (order r). split. exact (range r hr). exact ok. }
    rewrite empty in pos. inversion pos.
  - reflexivity.
Qed.

Theorem zeroEvent m n d truth v order :
    count truth m = 0 -> (forall x, x < n -> forall j, j < m -> order x j < m) ->
    forall x, x < n -> errorEvent m d truth v order x = false.
Proof.
  intros empty range x hx. unfold errorEvent. apply noTrue. exact empty. exact (range x hx).
Qed.

Theorem zeroFWER m n d truth v order :
    count truth m = 0 -> (forall x, x < n -> forall j, j < m -> order x j < m) ->
    count (errorEvent m d truth v order) n = 0.
Proof.
  intros empty range. destruct (Nat.eq_dec (count (errorEvent m d truth v order) n) 0) as [zero|nz].
  - exact zero.
  - destruct (proj1 (hit _ n) (proj1 (Nat.neq_0_lt_0 _) nz)) as [x [hx err]].
    rewrite (zeroEvent m n d truth v order empty range x hx) in err. discriminate.
Qed.

Theorem strongAll m n d truth raw order missing :
    0 < n -> 0 < d ->
    (forall i, i < m -> forall x, x < n -> raw i x <= d) ->
    (forall i, i < m -> truth i = true -> UniformP n d (raw i)) ->
    (forall x, x < n -> Ranked m (fun i => fill d raw missing i x) (order x)) ->
    count (errorEvent m d truth (fill d raw missing) order) n * 20 <= n.
Proof.
  intros atoms den range valid ranked.
  destruct (Nat.eq_dec (count truth m) 0) as [empty|nz].
  - assert (bound : forall x, x < n -> forall j, j < m -> order x j < m).
    { intros x hx. exact (inside _ _ _ (ranked x hx)). }
    rewrite (zeroFWER m n d truth (fill d raw missing) order empty bound). apply Nat.le_0_l.
  - exact (strong m n d truth raw order missing atoms den
      (proj1 (Nat.neq_0_lt_0 _) nz) range valid ranked).
Qed.

Theorem strongRanksAll m n truth scores order missing :
    0 < n ->
    (forall x, x < n ->
      Ranked m (fun i => fill n (fun j => rank n (scores j)) missing i x) (order x)) ->
    count (errorEvent m n truth (fill n (fun j => rank n (scores j)) missing) order) n * 20 <= n.
Proof.
  intros atoms ranked. apply (strongAll m n n truth (fun j => rank n (scores j)) order missing atoms atoms).
  - intros i _ x _. apply bounded.
  - intros i _ _. apply rankValid.
  - exact ranked.
Qed.

Print Assumptions HolmControl.bounded.
Print Assumptions HolmControl.subset.
Print Assumptions HolmControl.extend.
Print Assumptions HolmControl.hit.
Print Assumptions HolmControl.subsetOn.
Print Assumptions HolmControl.minimumOn.
Print Assumptions HolmControl.addColumn.
Print Assumptions HolmControl.unionBound.
Print Assumptions HolmControl.sumBits.
Print Assumptions HolmControl.atMostOne.
Print Assumptions HolmControl.rankedCount.
Print Assumptions HolmControl.subLower.
Print Assumptions HolmControl.timesAdd.
Print Assumptions HolmControl.timesAssoc.
Print Assumptions HolmControl.suffix.
Print Assumptions HolmControl.firstTrue.
Print Assumptions HolmControl.throughIff.
Print Assumptions HolmControl.badIff.
Print Assumptions HolmControl.firstThreshold.
Print Assumptions HolmControl.fillValid.
Print Assumptions HolmControl.scaledSum.
Print Assumptions HolmControl.marginal.
Print Assumptions HolmControl.strong.
Print Assumptions HolmControl.rankValid.
Print Assumptions HolmControl.strongRanks.
Print Assumptions HolmControl.noTrue.
Print Assumptions HolmControl.zeroEvent.
Print Assumptions HolmControl.zeroFWER.
Print Assumptions HolmControl.strongAll.
Print Assumptions HolmControl.strongRanksAll.
End HolmControl.
