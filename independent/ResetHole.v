(* Four decisions. A reset replaces the incoming radius BEFORE testing
   safety. U_t carries the tested radius from t to t+1.
   The three floor tests concern exactly the edges 0->1, 1->2, 2->3. *)
From Coq Require Import Lists.List.
Import ListNotations.

Module ResetHole.

Inductive time : Type := t0 | t1 | t2 | t3.
Definition times := [t0; t1; t2; t3].
Definition eta (t : time) : nat :=
  match t with t2 => 1 | _ => 0 end.
Definition safe (x : nat) : bool := Nat.leb x 2.
Definition U0 (x : nat) := x.
Definition U1 (x : nat) := x.
Definition U2 (x : nat) := 3 * x.

Definition floors : list bool :=
  [Nat.leb (eta t1) (U0 (eta t0));
   Nat.leb (eta t2) (U1 (eta t1));
   Nat.leb (eta t3) (U2 (eta t2))].

Record Plan := plan { a0 : bool; a1 : bool; a2 : bool; a3 : bool }.
Definition keep := plan false false false false.
Definition only (t : time) : Plan :=
  match t with
  | t0 => plan true false false false
  | t1 => plan false true false false
  | t2 => plan false false true false
  | t3 => plan false false false true
  end.

Definition radii (r : nat) (p : Plan) : list nat :=
  let x0 := if a0 p then eta t0 else r in
  let x1 := if a1 p then eta t1 else U0 x0 in
  let x2 := if a2 p then eta t2 else U1 x1 in
  let x3 := if a3 p then eta t3 else U2 x2 in
  [x0; x1; x2; x3].
Definition passes (r : nat) (p : Plan) : bool := forallb safe (radii r p).

Definition latest (p : Plan) : option time :=
  if a3 p then Some t3 else if a2 p then Some t2 else
  if a1 p then Some t1 else if a0 p then Some t0 else None.

(* The table predicts all four safety tests from the last reset alone
   for each of the two initial radii. None denotes an empty plan. *)
Definition prediction (without : bool) (last : option time) : bool :=
  match last with None => without | Some t2 => false | _ => true end.

Lemma reset_safety : map (fun t => safe (eta t)) times =
    [true; true; true; true].
Proof. reflexivity. Qed.

Lemma floor_failure : floors = [true; false; true].
Proof. reflexivity. Qed.

Lemma no_reset_one : radii 1 keep = [1; 1; 1; 3] /\ passes 1 keep = false.
Proof. split; reflexivity. Qed.

Lemma hole : filter (fun t => passes 1 (only t)) times = [t0; t1; t3].
Proof. reflexivity. Qed.

(* Exhaust all 16 plans. Each listed last reset is realized by its
   singleton plan. No earlier choices can rescue a final reset at t2. *)
Theorem exact_latest : forall p : Plan,
    (passes 1 p, passes 0 p) =
    (prediction false (latest p), prediction true (latest p)).
Proof. intros [b0 b1 b2 b3]. destruct b0, b1, b2, b3; reflexivity. Qed.

Theorem extra_reset_breaks_safety :
    radii 0 keep = [0; 0; 0; 0] /\ passes 0 keep = true /\
    radii 0 (only t2) = [0; 0; 1; 3] /\ passes 0 (only t2) = false.
Proof. repeat split; reflexivity. Qed.

End ResetHole.

Print Assumptions ResetHole.reset_safety.
Print Assumptions ResetHole.floor_failure.
Print Assumptions ResetHole.no_reset_one.
Print Assumptions ResetHole.hole.
Print Assumptions ResetHole.exact_latest.
Print Assumptions ResetHole.extra_reset_breaks_safety.
