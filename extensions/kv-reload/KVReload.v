(* Same one-decision model as KVReload.lean. This version additionally
   computes a minimum using an option-valued scan. The unit and shift are
   common to every score. "near" bounds logit changes along the replacement
   path, including interactions. The file estimates no model parameters. *)
From Coq Require Import List PeanoNat.
Import ListNotations.
Module KVReload.

Definition near (r x y : nat) := x <= y + r /\ y <= x + r.

Lemma triangle : forall x y z a b,
  near a x y -> near b y z -> near (a+b) x z.
Proof.
  intros x y z a b [xy yx] [yz zy]. split.
  - rewrite (Nat.add_comm a b), Nat.add_assoc.
    exact (Nat.le_trans _ _ _ xy (proj1 (Nat.add_le_mono_r _ _ a) yz)).
  - rewrite Nat.add_assoc.
    exact (Nat.le_trans _ _ _ zy (proj1 (Nat.add_le_mono_r _ _ b) yx)).
Qed.

Fixpoint budget (base : nat) (e : nat -> nat) (n : nat) :=
  match n with
  | 0 => base
  | S i => budget base e i + e i
  end.

Definition effect (pre post : nat -> nat) (reload : nat -> bool) i :=
  if reload i then post i else pre i.
Definition price n readCost reload :=
  budget 0 (effect (fun _ => 0) readCost reload) n.

Lemma accumulate : forall base x state e n,
  near base x (state 0) ->
  (forall i, i < n -> near (e i) (state i) (state (S i))) ->
  near (budget base e n) x (state n).
Proof.
  intros base x state e n init. induction n as [|n ih].
  - intros _. exact init.
  - intros step. apply triangle with (y := state n).
    + apply ih. intros i hi. apply step. exact (le_S _ _ hi).
    + apply step. exact (le_n _).
Qed.

Lemma preserve : forall w v w' v' r d,
  near r w w' -> near r v v' -> v' + d <= w' -> r + r < d -> v < w.
Proof.
  intros w v w' v' r d [_ winner] [rival _] gap slack.
  apply (proj2 (Nat.add_lt_mono_r v w r)).
  eapply Nat.le_lt_trans.
  - exact (proj1 (Nat.add_le_mono_r _ _ r) rival).
  - rewrite <- Nat.add_assoc. eapply Nat.lt_le_trans.
    + exact (proj1 (Nat.add_lt_mono_l _ _ v') slack).
    + exact (Nat.le_trans _ _ _ gap winner).
Qed.

(* This version needs a gap only for the recomputed candidate. *)
Theorem rechecked_winner {V : Type} (n base d : nat) (e : nat -> nat)
    (exactScore : V -> nat) (state : V -> nat -> nat) (w : V)
    (init : forall j, near base (exactScore j) (state j 0))
    (step : forall j i, i < n -> near (e i) (state j i) (state j (S i)))
    (gap : forall j, j <> w -> state j n + d <= state w n)
    (ok : budget base e n + budget base e n < d) :
    forall j, j <> w -> exactScore j < exactScore w.
Proof.
  intros j hj.
  assert (within : forall k, near (budget base e n) (exactScore k) (state k n)).
  { intro k. apply accumulate. apply init. apply step. }
  exact (preserve _ _ _ _ _ _ (within w) (within j) (gap j hj) ok).
Qed.

Section Search.
Context {P : Type}.
Variable r cost : P -> nat.
Variable d : nat.
Definition pass p := r p + r p < d.
Definition best (ps : list P) (answer : option P) : Prop :=
  match answer with
  | None => forall p, In p ps -> ~pass p
  | Some p => In p ps /\ pass p /\
      forall q, In q ps -> pass q -> cost p <= cost q
  end.

Fixpoint minimum (ps : list P) : option P :=
  match ps with
  | [] => None
  | a :: tail =>
      let old := minimum tail in
      if r a + r a <? d then
        match old with
        | None => Some a
        | Some b => if cost a <=? cost b then Some a else Some b
        end
      else old
  end.

Theorem minimum_correct : forall ps, best ps (minimum ps).
Proof.
  induction ps as [|a ps ih].
  - intros p nope. inversion nope.
  - cbn [minimum].
    destruct (r a + r a <? d) eqn:test.
    + apply Nat.ltb_lt in test.
      destruct (minimum ps) as [b|].
      * destruct ih as [hb [ok low]].
        destruct (cost a <=? cost b) eqn:le.
        -- apply Nat.leb_le in le.
           split. left. reflexivity. split. exact test.
           intros q [eq|h] valid.
           ++ subst. exact (le_n _).
           ++ exact (Nat.le_trans _ _ _ le (low q h valid)).
        -- apply Nat.leb_gt in le.
           split. right. exact hb. split. exact ok.
           intros q [eq|h] valid.
           ++ subst. exact (Nat.lt_le_incl _ _ le).
           ++ exact (low q h valid).
      * split. left. reflexivity. split. exact test.
        intros q [eq|h] valid.
        -- subst. exact (le_n _).
        -- exfalso. exact (ih q h valid).
    + apply Nat.ltb_ge in test.
      assert (no : ~pass a) by exact (proj1 (Nat.le_ngt _ _) test).
      destruct (minimum ps) as [b|].
      * destruct ih as [hb [ok low]].
        split. right. exact hb. split. exact ok.
        intros q [eq|h] valid.
        -- subst. exfalso. exact (no valid).
        -- exact (low q h valid).
      * intros q [eq|h] valid.
        -- subst. exact (no valid).
        -- exact (ih q h valid).
Qed.
End Search.

Section Decision.
Context {P V : Type}.
Variable ps : list P.
Variable reload : P -> nat -> bool.
Variable n base d : nat.
Variable pre post readCost : nat -> nat.
Variable exactScore : V -> nat.
Variable state : P -> V -> nat -> nat.
Variable w : P -> V.
Definition radius p := budget base (effect pre post (reload p)) n.
Definition payment p := price n readCost (reload p).
Hypothesis init : forall p, In p ps -> forall j,
  near base (exactScore j) (state p j 0).
Hypothesis step : forall p, In p ps -> forall j i, i < n ->
  near (effect pre post (reload p) i) (state p j i) (state p j (S i)).
Hypothesis gap : forall p, In p ps -> forall j, j <> w p ->
  state p j n + d <= state p (w p) n.

Theorem certified_minimum :
  match minimum radius payment d ps with
  | None => forall p, In p ps -> ~pass radius d p
  | Some p => In p ps /\ pass radius d p /\
      (forall q, In q ps -> pass radius d q -> payment p <= payment q) /\
      forall j, j <> w p -> exactScore j < exactScore (w p)
  end.
Proof.
  pose proof (minimum_correct radius payment d ps) as h.
  destruct (minimum radius payment d ps) as [p|].
  - destruct h as [hp [ok low]]. split. exact hp. split. exact ok. split. exact low.
    exact (rechecked_winner n base d (effect pre post (reload p)) exactScore
      (state p) (w p) (init p hp) (step p hp) (gap p hp) ok).
  - exact h.
Qed.
End Decision.

Theorem equality_tie :
  near 1 1 2 /\ near 1 1 0 /\ 0 + (1+1) = 2 /\ ~ 1 < 1.
Proof. repeat split; try exact (Nat.lt_irrefl _); repeat constructor. Qed.

Theorem separate_tests_fail :
  1 + 1 < 3 /\ near 1 1 2 /\ near 1 2 3 /\ near 1 2 1 /\ near 1 1 0 /\
  0 + 3 = 3 /\ 1 < 2.
Proof. repeat split; repeat constructor. Qed.

(* At equality a consistent pair of tables may still agree. *)
Theorem equality_agreement :
  near 1 3 2 /\ near 1 0 0 /\ 0 + (1+1) = 2 /\ 0 < 3.
Proof. repeat split; repeat constructor. Qed.

(* Exact (1,2), pre (4,0) at radius 3, post (2,1) at radius 1.
   The old margin would certify a wrong post-reload winner. *)
Theorem stale_gap :
  near 3 1 4 /\ near 3 2 0 /\ near 1 1 2 /\ near 1 2 1 /\
  0 + (1+1) < 4 /\ 1 + (1+1) >= 2 /\ 1 < 2.
Proof. repeat split; repeat constructor. Qed.

End KVReload.

Print Assumptions KVReload.triangle.
Print Assumptions KVReload.accumulate.
Print Assumptions KVReload.preserve.
Print Assumptions KVReload.rechecked_winner.
Print Assumptions KVReload.minimum_correct.
Print Assumptions KVReload.certified_minimum.
Print Assumptions KVReload.equality_tie.
Print Assumptions KVReload.separate_tests_fail.
Print Assumptions KVReload.equality_agreement.
Print Assumptions KVReload.stale_gap.
