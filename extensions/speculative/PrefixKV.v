(* All heads. Each word may encode K, V or the scale used by this cell. *)
From Coq Require Import List PeanoNat.
Import ListNotations.
Module PrefixKV.

Definition Row := nat -> nat -> nat.
Record Cache := make { live : nat; word : nat -> Row; side : nat -> nat }.

Definition Same (s t : Cache) :=
  live s = live t /\ (forall i, i < live s -> forall h d, word s i h d = word t i h d) /\
  (forall k, side s k = side t k).

Definition push (s : Cache) (x : Row) :=
  make (S (live s)) (fun i => if Nat.eqb i (live s) then x else word s i) (side s).

Fixpoint write (s : Cache) (xs : list Row) :=
  match xs with
  | [] => s
  | x :: rest => write (push s x) rest
  end.

Definition rollback (scratch : Cache) (n : nat) (snapshot : nat -> nat) :=
  make n (word scratch) snapshot.

Definition observe (s : Cache) (i h d : nat) :=
  if Nat.ltb i (live s) then Some (word s i h d) else None.

Theorem length (s : Cache) (xs : list Row) :
  live (write s xs) = live s + List.length xs.
Proof.
  revert s. induction xs as [|x xs IH]; intro s; simpl.
  - symmetry. apply Nat.add_0_r.
  - rewrite IH. simpl. symmetry. apply Nat.add_succ_r.
Qed.

Theorem split (s : Cache) (xs ys : list Row) :
  write s (xs ++ ys) = write (write s xs) ys.
Proof.
  revert s. induction xs as [|x xs IH]; intro s; simpl.
  - reflexivity.
  - apply IH.
Qed.

Theorem earlier (s : Cache) (x : Row) (i : nat) :
  i < live s -> word (push s x) i = word s i.
Proof.
  intro H. simpl. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ H)). reflexivity.
Qed.

Theorem prefixWords (s : Cache) (xs : list Row) (i : nat) :
  i < live s -> word (write s xs) i = word s i.
Proof.
  revert s. induction xs as [|x xs IH]; intros s H.
  - reflexivity.
  - change (word (write (push s x) xs) i = word s i).
    rewrite IH. apply earlier. exact H. simpl. apply Nat.lt_lt_succ_r. exact H.
Qed.

Theorem restore (s : Cache) (kept bad : list Row) (saved : nat -> nat) :
  (forall k, saved k = side (write s kept) k) ->
  Same (rollback (write s (kept ++ bad)) (live s + List.length kept) saved) (write s kept).
Proof.
  intro H. rewrite split, <- length. unfold Same. simpl. split; [reflexivity|].
  split; [|exact H]. intros i hi h d. rewrite prefixWords by exact hi. reflexivity.
Qed.

Theorem readSame (s t : Cache) (i h d : nat) :
  Same s t -> observe s i h d = observe t i h d.
Proof.
  intros [L [W _]]. unfold observe. rewrite <- L. destruct (i <? live s) eqn:E.
  - apply Nat.ltb_lt in E. rewrite W by exact E. reflexivity.
  - reflexivity.
Qed.

Fixpoint scan {A : Type} (f : A -> option nat -> A) (s : Cache) (a : A)
    (xs : list (nat * nat * nat)) : A :=
  match xs with
  | [] => a
  | (i,h,d) :: rest => scan f s (f a (observe s i h d)) rest
  end.

Theorem noninterference {A : Type} (f : A -> option nat -> A) (s t : Cache) (a : A)
    (xs : list (nat * nat * nat)) :
  Same s t -> scan f s a xs = scan f t a xs.
Proof.
  intro H. revert a. induction xs as [|[[i h] d] xs IH]; intro a; simpl.
  - reflexivity.
  - rewrite (readSame s t i h d H). apply IH.
Qed.

Definition page (n scale : nat) :=
  make n (fun _ _ d => if Nat.eqb d 0 then 1 else scale) (fun _ => 0).

Definition decode (s : Cache) := word s 0 0 0 * word s 0 0 1.

Theorem pointerOnly :
    let good := page 1 1 in
    let bad := rollback (page 2 100) 1 (side good) in
    live bad = live good /\ word bad 0 0 0 = word good 0 0 0 /\
    decode bad <> decode good /\ ~ Same bad good.
Proof.
  cbv zeta. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|].
  intros [_ [H _]]. specialize (H 0 (Nat.lt_0_succ 0) 0 1). discriminate.
Qed.

End PrefixKV.
Print Assumptions PrefixKV.length.
Print Assumptions PrefixKV.split.
Print Assumptions PrefixKV.earlier.
Print Assumptions PrefixKV.prefixWords.
Print Assumptions PrefixKV.restore.
Print Assumptions PrefixKV.readSame.
Print Assumptions PrefixKV.noninterference.
Print Assumptions PrefixKV.pointerOnly.
