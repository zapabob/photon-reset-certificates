From Coq Require Import PeanoNat.
Require PublishedRows.
Import PublishedRows.PublishedRows.
Module GreedyPacking.

(* For reference rows [0,T), store one past the last paid right endpoint.
   Zero means that no endpoint was paid. The left endpoints may vary freely. *)
Definition due (u l : nat) (b : bool) : bool :=
  if Nat.leb u l then b else false.

Fixpoint cursor (left : nat -> nat) (miss : nat -> bool) (t : nat) : nat :=
  match t with
  | 0 => 0
  | S i => if due (cursor left miss i) (left i) (miss i)
           then S i else cursor left miss i
  end.

Definition schedule (left : nat -> nat) (miss : nat -> bool) (t : nat) : bool :=
  due (cursor left miss t) (left t) (miss t).

Definition Earlier (g : nat -> bool) (a t : nat) : Prop :=
  exists i, a <= i /\ i < t /\ g i = true.

Section Proofs.
Variable left : nat -> nat.
Variable miss : nat -> bool.

Theorem cursorStep (t : nat) :
  cursor left miss (S t) = if schedule left miss t then S t else cursor left miss t.
Proof. reflexivity. Qed.

Theorem cursorBound (t : nat) : cursor left miss t <= t.
Proof.
  induction t as [|t IH].
  - apply Nat.le_refl.
  - rewrite cursorStep. destruct (schedule left miss t).
    + apply Nat.le_refl.
    + exact (Nat.le_trans _ _ _ IH (Nat.le_succ_diag_r t)).
Qed.

Theorem cursorHit (a t : nat) :
  a < cursor left miss t <-> Earlier (schedule left miss) a t.
Proof.
  induction t as [|t IH].
  - split.
    + intro H. exact (False_rect _ (Nat.nlt_0_r a H)).
    + intros [i [_ [hi _]]]. exact (False_rect _ (Nat.nlt_0_r i hi)).
  - rewrite cursorStep. destruct (schedule left miss t) eqn:E.
    + split.
      * intro H. exists t. split. exact (le_S_n _ _ H).
        split. apply Nat.lt_succ_diag_r. exact E.
      * intros [i [ai [hi _]]]. exact (Nat.le_lt_trans _ _ _ ai hi).
    + split.
      * intro H. destruct (proj1 IH H) as [i [ai [hi paid]]].
        exists i. split. exact ai. split.
        exact (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r t)). exact paid.
      * intros [i [ai [hi paid]]].
        destruct (Nat.lt_eq_cases i t) as [cases _].
        destruct (cases (le_S_n _ _ hi)) as [lt|eq].
        -- apply (proj2 IH). exists i. exact (conj ai (conj lt paid)).
        -- subst i. rewrite E in paid. discriminate.
Qed.

Theorem criterion (t : nat) :
  schedule left miss t = true <->
  miss t = true /\ ~ Earlier (schedule left miss) (left t) t.
Proof.
  pose proof (cursorHit (left t) t) as hit.
  unfold schedule at 1. unfold due.
  destruct (Nat.leb (cursor left miss t) (left t)) eqn:E.
  - apply Nat.leb_le in E. split.
    + intro H. split. exact H. intro earlier.
      exact (proj1 (Nat.le_ngt _ _) E (proj2 hit earlier)).
    + intros [failed _]. exact failed.
  - apply Nat.leb_gt in E. split.
    + discriminate.
    + intros [_ no]. exact (False_rect _ (no (proj1 hit E))).
Qed.

Theorem widen (k a b : nat) (w : Packing left miss k a) (le : a <= b) :
  Packing left miss k b.
Proof.
  destruct w as [a | a k t lt valid failed prev].
  - apply empty.
  - exact (more left miss b k t (Nat.lt_le_trans _ _ _ lt le) valid failed prev).
Qed.

Theorem covers (T : nat) (valid : forall t, t < T -> miss t = true -> left t <= t) :
  Covers left miss (schedule left miss) T.
Proof.
  intros t lt failed.
  destruct (Nat.lt_ge_cases (left t) (cursor left miss t)) as [lo|ge].
  - destruct (proj1 (cursorHit (left t) t) lo) as [i [ai [hi paid]]].
    exists i. exact (conj ai (conj (Nat.lt_le_incl _ _ hi) paid)).
  - exists t. split. exact (valid t lt failed). split. apply Nat.le_refl.
    apply (proj2 (criterion t)). split. exact failed.
    intro earlier. exact (proj1 (Nat.le_ngt _ _) ge (proj2 (cursorHit _ _) earlier)).
Qed.

(* A new payment adds a row disjoint from the entire previous packing. *)
Theorem packingAt (T : nat) (valid : forall t, t < T -> miss t = true -> left t <= t) :
  Packing left miss (cost (schedule left miss) T) (cursor left miss T).
Proof.
  induction T as [|t IH].
  - apply empty.
  - specialize (IH (fun i hi => valid i (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r t)))).
    rewrite cursorStep. cbn [cost]. destruct (schedule left miss t) eqn:E.
    + destruct (proj1 (criterion t) E) as [failed no].
      apply (more left miss (S t) _ t (Nat.lt_succ_diag_r t)
                  (valid t (Nat.lt_succ_diag_r t) failed) failed).
      apply (widen _ _ _ IH). apply Nat.nlt_ge. intro lt.
      exact (no (proj1 (cursorHit _ _) lt)).
    + exact IH.
Qed.

Theorem packing (T : nat) (valid : forall t, t < T -> miss t = true -> left t <= t) :
  Packing left miss (cost (schedule left miss) T) T.
Proof. exact (widen _ _ _ (packingAt T valid) (cursorBound T)). Qed.

Theorem minimal (T : nat) (valid : forall t, t < T -> miss t = true -> left t <= t)
    (p : nat -> bool) (ok : Covers left miss p T) :
  cost (schedule left miss) T <= cost p T.
Proof. exact (PublishedRows.PublishedRows.lower left miss p _ T (packing T valid) ok). Qed.

Theorem realize (T : nat) (valid : forall t, t < T -> miss t = true -> left t <= t) :
  exists g, (forall t, g t = true <-> miss t = true /\ ~ Earlier g (left t) t) /\
    Covers left miss g T /\ Packing left miss (cost g T) T /\
    forall p, Covers left miss p T -> cost g T <= cost p T.
Proof.
  exists (schedule left miss).
  exact (conj criterion (conj (covers T valid) (conj (packing T valid) (minimal T valid)))).
Qed.
End Proofs.
End GreedyPacking.
Print Assumptions GreedyPacking.cursorStep.
Print Assumptions GreedyPacking.cursorBound.
Print Assumptions GreedyPacking.cursorHit.
Print Assumptions GreedyPacking.criterion.
Print Assumptions GreedyPacking.widen.
Print Assumptions GreedyPacking.covers.
Print Assumptions GreedyPacking.packingAt.
Print Assumptions GreedyPacking.packing.
Print Assumptions GreedyPacking.minimal.
Print Assumptions GreedyPacking.realize.
