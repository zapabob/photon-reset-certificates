From Coq Require Import List PeanoNat.
Require SpeculativePrefix.
Import SpeculativePrefix.SpeculativePrefix.
Module PublishedRows.

Fixpoint cost (p : nat -> bool) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S i => if p i then S (cost p i) else cost p i
  end.

Definition Covers (left : nat -> nat) (miss p : nat -> bool) (T : nat) :=
  forall t, t < T -> miss t = true -> exists i, left t <= i /\ i <= t /\ p i = true.

Inductive Packing (left : nat -> nat) (miss : nat -> bool) : nat -> nat -> Prop :=
  | empty (T : nat) : Packing left miss 0 T
  | more (T k t : nat) : t < T -> left t <= t -> miss t = true ->
      Packing left miss k (left t) -> Packing left miss (S k) T.

Theorem step (p : nat -> bool) (n : nat) : cost p n <= cost p (S n).
Proof. simpl. destruct (p n). apply Nat.le_succ_diag_r. apply Nat.le_refl. Qed.

Theorem monotone (p : nat -> bool) (i n : nat) : i <= n -> cost p i <= cost p n.
Proof.
  intro H. induction H. apply Nat.le_refl. eapply Nat.le_trans. exact IHle. apply step.
Qed.

Theorem lower (left : nat -> nat) (miss p : nat -> bool) (k T : nat) :
  Packing left miss k T -> Covers left miss p T -> k <= cost p T.
Proof.
  intro W. induction W as [T | T k t lt le failed _ IH]; intro ok.
  - apply Nat.le_0_l.
  - destruct (ok t lt failed) as [i [lo [hi paid]]].
    assert (before : k <= cost p (left t)).
    { apply IH. intros u hu. apply ok. eapply Nat.lt_trans. exact hu.
      exact (Nat.le_lt_trans _ _ _ le lt). }
    apply Nat.le_trans with (cost p (S i)).
    + simpl. rewrite paid. apply le_n_S. eapply Nat.le_trans. exact before.
      apply monotone. exact lo.
    + apply monotone. exact (Nat.le_lt_trans _ _ _ hi lt).
Qed.

Theorem optimum (left : nat -> nat) (miss : nat -> bool) (k T : nat)
    (verify : (nat -> bool) -> Predictor) (draft : (nat -> bool) -> list nat)
    (r : Predictor) (h : History) (stop : nat -> bool) (cap : nat) (chosen : nat -> bool) :
    Packing left miss k T ->
    Covers left miss chosen T -> cost chosen T <= k ->
    (forall p, Covers left miss p T -> length (emit (verify p) h (draft p) stop cap) <= T) ->
    (forall p, Covers left miss p T -> forall i, i < T ->
      verify p (afterRows r h i) = r (afterRows r h i)) ->
    let tokens := emit (verify chosen) h (draft chosen) stop cap in
    tokens = greedy r h (length tokens) /\ cost chosen T = k /\
      forall p, Covers left miss p T -> cost chosen T <= cost p T.
Proof.
  intros W pick budget horizon sound.
  apply (scheduleTransfer (fun p => Covers left miss p T) (fun p => cost p T)
    verify draft r h stop cap k chosen pick budget).
  - intros p ok. exact (lower left miss p k T W ok).
  - intros p ok i hi. apply sound; [assumption|].
    exact (Nat.lt_le_trans _ _ _ hi (horizon p ok)).
Qed.

Theorem paidZero : cost (fun _ => false) 1 = 0 /\ cost (fun _ => true) 1 = 1.
Proof. split; reflexivity. Qed.

End PublishedRows.
Print Assumptions PublishedRows.step.
Print Assumptions PublishedRows.monotone.
Print Assumptions PublishedRows.lower.
Print Assumptions PublishedRows.optimum.
Print Assumptions PublishedRows.paidZero.
