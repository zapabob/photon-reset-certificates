(* Row-wise equivalence and an independent two-step trace. *)
Module ResetRows.
Section Row.
Variables (E I : Type) (le : E -> E -> Prop).
Hypotheses (refl : forall a, le a a)
           (trans : forall a b c, le a b -> le b c -> le a c).
Variables (earlier : I -> I -> Prop) (x : I -> E) (now : I).
Definition lower (S : E -> Prop) :=
  forall a b, le a b -> S b -> S a.
Theorem row_criterion :
  (forall S, lower S -> S (x now) ->
    forall i j, earlier i j -> S (x i) -> S (x j)) <->
  (forall i j, earlier i j -> le (x j) (x i) \/ le (x j) (x now)).
Proof.
  split.
  - intros stable i j h.
    pose (S := fun z => le z (x i) \/ le z (x now)).
    assert (down : lower S).
    { intros a b ab [bi|bt].
      + left. exact (trans _ _ _ ab bi).
      + right. exact (trans _ _ _ ab bt). }
    exact (stable S down (or_intror (refl _)) i j h (or_introl (refl _))).
  - intros alt S down safe i j h ok.
    destruct (alt i j h) as [ji|jt].
    + exact (down _ _ ji ok).
    + exact (down _ _ jt safe).
Qed.
End Row.

(* Ordered columns: never, reset at zero, reset at one (last row only).
   Initial radius 2, identity updates, thresholds 2 then 1. *)
Definition r0 (a : bool) := if a then 0 else 2.
Definition r1 (a b : bool) := if b then 1 else r0 a.
Definition charge (a : bool) := if a then 1 else 0.
Definition cost (a b : bool) := charge a + charge b.
Definition feasible a b := r0 a <= 2 /\ r1 a b <= 1.
Definition g0 := negb (Nat.leb 2 2).
Definition g1 := negb (Nat.leb (r0 g0) 1).
Theorem alternatives :
  r0 true <= r0 false /\
  (r1 true false <= r1 false false \/ r1 true false <= 1) /\
  (r1 false true <= r1 false false \/ r1 false true <= 1) /\
  (r1 false true <= r1 true false \/ r1 false true <= 1).
Proof. repeat split; first [right; repeat constructor | repeat constructor]. Qed.

Theorem count_min :
  feasible g0 g1 /\ forall a b, feasible a b -> cost g0 g1 <= cost a b.
Proof.
  split.
  - split; repeat constructor.
  - intros [] [] [_ ok]; simpl in *; try (repeat constructor).
    inversion ok as [|? smaller]. inversion smaller.
Qed.
Theorem tie_radius_fails :
  g0 = false /\ g1 = true /\ feasible true false /\
  cost g0 g1 = cost true false /\ r1 true false < r1 g0 g1.
Proof. repeat split; repeat constructor. Qed.
End ResetRows.
Print Assumptions ResetRows.row_criterion.
Print Assumptions ResetRows.alternatives.
Print Assumptions ResetRows.count_min.
Print Assumptions ResetRows.tie_radius_fails.
