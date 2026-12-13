(* Stand-alone length transport. No imports or arithmetic decision procedures.
   Addition recurses on the left and a new interval is added on the left.
   The analytic estimates enter as premises of an existential certificate. *)
Module LengthProof.

Inductive Tick : Set := origin : Tick | next : Tick -> Tick.
Definition two := next (next origin).

Fixpoint add (x y : Tick) : Tick :=
  match x with origin => y | next i => next (add i y) end.
Fixpoint times (x y : Tick) : Tick :=
  match x with origin => origin | next i => add y (times i y) end.
Fixpoint le (x y : Tick) : Prop :=
  match x, y with
  | origin, _ => True
  | next _, origin => False
  | next i, next j => le i j
  end.
Fixpoint mass (f : Tick -> Tick) (n : Tick) : Tick :=
  match n with origin => origin | next i => add (f i) (mass f i) end.

Lemma self_le : forall x, le x x.
Proof. induction x as [|x ih]. exact I. exact ih. Qed.

Lemma trans : forall x y z, le x y -> le y z -> le x z.
Proof.
  induction x as [|x ih]. intros. exact I.
  intros y z h k. destruct y as [|y]. destruct h.
  destruct z as [|z]. destruct k. exact (ih y z h k).
Qed.

Lemma step : forall x, le x (next x).
Proof. induction x as [|x ih]. exact I. exact ih. Qed.

Lemma split_order : forall x y, le x y \/ le (next y) x.
Proof.
  induction x as [|x ih]. intro y. left. exact I.
  intro y. destruct y as [|y]. right. exact I. exact (ih y).
Qed.

Lemma no_successor : forall x, le (next x) x -> False.
Proof. induction x as [|x ih]. exact (fun h => h). exact ih. Qed.

Lemma extend : forall n a, le a (add n a).
Proof.
  induction n as [|n ih]. intro a. exact (self_le a).
  intro a. exact (trans _ _ _ (ih a) (step (add n a))).
Qed.

Lemma add_mono : forall a b c d, le a b -> le c d -> le (add a c) (add b d).
Proof.
  induction a as [|a ih].
  - intros b c d _ h. exact (trans _ _ _ h (extend b d)).
  - intros b c d h k. destruct b as [|b]. destruct h.
    exact (ih b c d h k).
Qed.

Lemma times_mono : forall a b c, le a b -> le (times a c) (times b c).
Proof.
  induction a as [|a ih]. intros. exact I.
  intros b c h. destruct b as [|b]. destruct h.
  exact (add_mono _ _ _ _ (self_le c) (ih b c h)).
Qed.

Lemma add_assoc : forall a b c, add (add a b) c = add a (add b c).
Proof.
  induction a as [|a ih]. reflexivity.
  intros b c. cbn. rewrite ih. reflexivity.
Qed.

Lemma distribute : forall a b c,
  times (add a b) c = add (times a c) (times b c).
Proof.
  induction a as [|a ih]. reflexivity.
  intros b c. cbn. rewrite ih, add_assoc. reflexivity.
Qed.

Lemma times_assoc : forall a b c,
  times (times a b) c = times a (times b c).
Proof.
  induction a as [|a ih]. reflexivity.
  intros b c. cbn. rewrite distribute, ih. reflexivity.
Qed.

Lemma mass_bound : forall f g n L,
  (forall i, le (next i) n -> le (g i) (times (f i) L)) ->
  le (mass g n) (times (mass f n) L).
Proof.
  intros f g n L. induction n as [|n ih].
  - intros. exact I.
  - intro local.
    assert (prev : forall i, le (next i) n -> le (g i) (times (f i) L)).
    { intros i hi. exact (local i (trans _ _ _ hi (step n))). }
    cbn [mass]. rewrite distribute.
    exact (add_mono _ _ _ _ (local n (self_le (next n))) (ih prev)).
Qed.

Lemma scaled_bound : forall f g n m E L,
  (forall i, le (next i) n -> le (g i) (times (f i) L)) ->
  le (mass f n) (times n (add (times m E) two)) ->
  le (mass g n) (times n (add (times m (times E L)) (times two L))).
Proof.
  intros f g n m E L local budget.
  pose proof (times_mono _ _ L budget) as upper.
  rewrite times_assoc, distribute, times_assoc in upper.
  exact (trans _ _ _ (mass_bound f g n L local) upper).
Qed.

(* At each precision m, a and b are upper source and lower image speed
   ticks on a common partition of n m intervals. Every k below J admits
   a witness beating the uniform slack c, for each c chosen in advance. *)
Definition Transport (E J L : Tick) : Prop :=
  exists (n : Tick -> Tick) (a b : Tick -> Tick -> Tick),
    (forall m i, le (next i) (n m) -> le (b m i) (times (a m i) L)) /\
    (forall m, le (mass (a m) (n m)) (times (n m) (add (times m E) two))) /\
    (forall k, le (next k) J -> forall c, exists m,
       le (next (times (n m) (add (times m k) c))) (mass (b m) (n m))).

Theorem transport_bound : forall E J L, Transport E J L -> le J (times E L).
Proof.
  intros E J L [n [a [b [local [budget witness]]]]].
  destruct (split_order J (times E L)) as [ok|small].
  - exact ok.
  - destruct (witness (times E L) small (times two L)) as [m lower].
    pose proof (scaled_bound (a m) (b m) (n m) m E L (local m) (budget m)) as upper.
    destruct (no_successor _ (trans _ _ _ lower upper)).
Qed.

(* The transports may have unrelated partitions. The triangle inequality
   must be justified for the underlying distances separately. *)
Theorem triangle_bound : forall E J L d H B Pre,
  Transport E J L -> Transport d H B -> le Pre (add J H) ->
  le Pre (add (times E L) (times d B)).
Proof.
  intros E J L d H B Pre state residual triangle.
  exact (trans _ _ _ triangle (add_mono _ _ _ _
    (transport_bound E J L state) (transport_bound d H B residual))).
Qed.

End LengthProof.

Print Assumptions LengthProof.self_le.
Print Assumptions LengthProof.trans.
Print Assumptions LengthProof.step.
Print Assumptions LengthProof.split_order.
Print Assumptions LengthProof.no_successor.
Print Assumptions LengthProof.extend.
Print Assumptions LengthProof.add_mono.
Print Assumptions LengthProof.times_mono.
Print Assumptions LengthProof.add_assoc.
Print Assumptions LengthProof.distribute.
Print Assumptions LengthProof.times_assoc.
Print Assumptions LengthProof.mass_bound.
Print Assumptions LengthProof.scaled_bound.
Print Assumptions LengthProof.transport_bound.
Print Assumptions LengthProof.triangle_bound.
