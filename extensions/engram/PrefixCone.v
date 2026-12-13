(* Index t counts inputs already being consumed. The output predicted
   from position t is indexed by S t. The representation A may itself
   be a vector. The table can implement the EOS cut and both n-gram
   orders. Its parameters and both initial histories must be fixed. *)
From Coq Require Import PeanoNat.
Module PrefixCone.

Record Four (A : Type) := four { a : A; b : A; c : A; d : A }.

Definition Same {X : Type} (x y : nat -> X) (n : nat) : Prop :=
  forall i, i < n -> x i = y i.

Definition Causal {X Y : Type} (f : (nat -> X) -> nat -> Y) : Prop :=
  forall x y t, Same x y (S t) -> f x t = f y t.

Definition tap {A : Type} (init s : nat -> A) (t lag : nat) : A :=
  if Nat.leb lag t then s (t - lag) else init (lag - t).

Definition lookup {X E : Type} (init : nat -> X) (table : X -> X -> X -> E)
    (x : nat -> X) (t : nat) : E :=
  table (x t) (tap init x t 1) (tap init x t 2).

Definition inject {X E A : Type}
    (init : nat -> X) (table : X -> X -> X -> E)
    (hidden : (nat -> X) -> nat -> Four A) (gate : Four A -> E -> Four A)
    (x : nat -> X) (t : nat) : Four A :=
  gate (hidden x t) (lookup init table x t).

Definition block {X E A : Type}
    (init : nat -> X) (hist : nat -> Four A) (table : X -> X -> X -> E)
    (hidden : (nat -> X) -> nat -> Four A) (gate : Four A -> E -> Four A)
    (norm : Four A -> Four A)
    (conv : Four A -> Four A -> Four A -> Four A -> Four A)
    (add : Four A -> Four A -> Four A -> Four A)
    (mix : Four A -> Four A) (x : nat -> X) (t : nat) : Four A :=
  let g := inject init table hidden gate x in
  let v := fun i => norm (g i) in
  mix (add (hidden x t) (g t)
    (conv (v t) (tap hist v t 3) (tap hist v t 6) (tap hist v t 9))).

Definition predict {X A : Type} (seed : X) (head : Four A -> X)
    (signal : (nat -> X) -> nat -> Four A) (x : nat -> X) (n : nat) : X :=
  match n with
  | 0 => seed
  | S t => head (signal x t)
  end.

Theorem tapSame {A : Type} (init s q : nat -> A) (t lag : nat)
    (same : Same s q (S t)) : tap init s t lag = tap init q t lag.
Proof.
  unfold tap. destruct (Nat.leb lag t).
  - apply same. apply Nat.lt_succ_r. apply Nat.le_sub_l.
  - reflexivity.
Qed.

Theorem lookupCausal {X E : Type} (init : nat -> X) (table : X -> X -> X -> E) :
    Causal (lookup init table).
Proof.
  intros x y t e. unfold lookup.
  rewrite (e t (Nat.lt_succ_diag_r t)), (tapSame init x y t 1 e), (tapSame init x y t 2 e).
  reflexivity.
Qed.

Theorem injectCausal {X E A : Type}
    (init : nat -> X) (table : X -> X -> X -> E)
    (hidden : (nat -> X) -> nat -> Four A) (gate : Four A -> E -> Four A)
    (ch : Causal hidden) : Causal (inject init table hidden gate).
Proof.
  intros x y t e. unfold inject.
  rewrite (ch x y t e), (lookupCausal init table x y t e). reflexivity.
Qed.

Theorem blockCausal {X E A : Type}
    (init : nat -> X) (hist : nat -> Four A) (table : X -> X -> X -> E)
    (hidden : (nat -> X) -> nat -> Four A) (gate : Four A -> E -> Four A)
    (norm : Four A -> Four A)
    (conv : Four A -> Four A -> Four A -> Four A -> Four A)
    (add : Four A -> Four A -> Four A -> Four A)
    (mix : Four A -> Four A) (ch : Causal hidden) :
    Causal (block init hist table hidden gate norm conv add mix).
Proof.
  intros x y t e.
  pose proof (injectCausal init table hidden gate ch) as cg.
  assert (ev : Same (fun i => norm (inject init table hidden gate x i))
                    (fun i => norm (inject init table hidden gate y i)) (S t)).
  { intros i lt. f_equal. apply cg.
    intros j hj. apply e. exact (Nat.lt_le_trans j (S i) (S t) hj lt). }
  unfold block. cbn zeta.
  rewrite (tapSame hist _ _ t 3 ev), (tapSame hist _ _ t 6 ev), (tapSame hist _ _ t 9 ev).
  rewrite (ch x y t e), (cg x y t e). reflexivity.
Qed.

Theorem nextStrict {X A : Type} (seed : X) (head : Four A -> X)
    (signal : (nat -> X) -> nat -> Four A) (cs : Causal signal) :
    forall x y n, Same x y n -> predict seed head signal x n = predict seed head signal y n.
Proof.
  intros x y [|t] e. reflexivity. unfold predict. rewrite (cs x y t e). reflexivity.
Qed.

Theorem staleHistory :
    let x := fun _ : nat => 0 in
    let y := fun i : nat => i in
    let table := fun _ a _ : nat => a in
    Same x y 1 /\
    lookup (fun _ => 0) table x 0 = lookup (fun _ => 0) table y 0 /\
    lookup (fun _ => x 1) table x 0 <> lookup (fun _ => y 1) table y 0.
Proof.
  cbn zeta. split.
  - intros i hi. pose proof (proj1 (Nat.lt_succ_r i 0) hi) as e.
    exact (eq_sym (proj1 (Nat.le_0_r i) e)).
  - split. reflexivity. discriminate.
Qed.

End PrefixCone.
Print Assumptions PrefixCone.tapSame.
Print Assumptions PrefixCone.lookupCausal.
Print Assumptions PrefixCone.injectCausal.
Print Assumptions PrefixCone.blockCausal.
Print Assumptions PrefixCone.nextStrict.
Print Assumptions PrefixCone.staleHistory.
