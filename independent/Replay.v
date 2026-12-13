(* Independent development. No imported arithmetic or decision procedure.
   The two Peano constructors and structural recursion give induction.
   The only other data used are Booleans, functions and logical connectives. *)
Module Replay.
Inductive P : Set := z : P | s : P -> P.
Fixpoint plus (a b : P) : P := match b with z => a | s n => s (plus a n) end.
Fixpoint times (x g : P) : P := match x with z => z | s n => plus (times n g) g end.
Fixpoint le (x y : P) : Prop :=
  match x, y with z,_ => True | s _,z => False | s m,s n => le m n end.
Definition lt (x y : P) := le (s x) y.

Lemma refl : forall a, le a a.
Proof. induction a; cbn; [exact I | exact IHa]. Qed.

Lemma trans : forall a b c, le a b -> le b c -> le a c.
Proof.
  induction a; intros b c H J; [exact I|].
  destruct b; [destruct H|]. destruct c; [destruct J|].
  exact (IHa b c H J).
Qed.

Lemma lift : forall a, le a (s a).
Proof. induction a; cbn; [exact I | exact IHa]. Qed.

Lemma strict : forall a, lt a a -> False.
Proof. unfold lt; induction a; cbn; [exact (fun x => x)|exact IHa]. Qed.

Lemma total : forall a b, le a b \/ lt b a.
Proof.
  induction a; intros b; [left;exact I|].
  destruct b; [right;exact I|]. exact (IHa b).
Qed.

Lemma right : forall a b, le a b -> forall c, le (plus a c) (plus b c).
Proof. intros a b H c. induction c; cbn; [exact H|exact IHc]. Qed.

Lemma left : forall c d, le c d -> forall a, le (plus a c) (plus a d).
Proof.
  induction c; intros d H a.
  - induction d; cbn; [apply refl|].
    apply (trans _ (plus a d)); [apply IHd;exact I | apply lift].
  - destruct d; [destruct H|]. exact (IHc d H a).
Qed.

Lemma mono : forall a b c d, le a b -> le c d -> le (plus a c) (plus b d).
Proof. intros a b c d H J. exact (trans _ _ _ (right a b H c) (left c d J b)). Qed.

Lemma assoc : forall a b c, plus (plus a b) c = plus a (plus b c).
Proof. intros a b c; induction c; cbn; [reflexivity|rewrite IHc;reflexivity]. Qed.

Lemma succPlus : forall a c, plus (s a) c = s (plus a c).
Proof. intros a c; induction c; cbn; [reflexivity | rewrite IHc;reflexivity]. Qed.

Lemma cancel : forall c a b, le (plus a c) (plus b c) -> le a b.
Proof. induction c; intros a b H; [exact H|exact (IHc a b H)]. Qed.

Lemma scale : forall a b k, le a b -> le (times a k) (times b k).
Proof.
  induction a; intros b k H; [exact I|]. destruct b; [destruct H|].
  apply right. apply IHa. exact H.
Qed.

Lemma score : forall u v a b r, le u (plus a r) -> le b (plus v r) ->
    lt (plus v (plus r r)) u -> lt b a.
Proof.
  intros u v a b r H J K. unfold lt in *.
  apply (cancel r). rewrite succPlus.
  pose proof (right _ _ J r) as M. rewrite assoc in M.
  exact (trans (s (plus b r)) (s (plus v (plus r r))) _ M (trans _ _ _ K H)).
Qed.

(* Clipping proves necessity even when a reference score lies below r. *)
Fixpoint cut (x r : P) : P :=
  match x,r with z,_ => z | s p,z => s p | s p,s q => cut p q end.
Lemma cutAdj : forall r x y, le (cut x r) y <-> le x (plus y r).
Proof.
  induction r; intros x y; destruct x; cbn; try exact (iff_refl _).
  apply IHr.
Qed.
Definition box (u r a : P) := le u (plus a r) /\ le a (plus u r).
Lemma plusGrow : forall a r, le a (plus a r).
Proof. intros. exact (left z r I a). Qed.
Lemma twice : forall u r, le u (plus (plus u r) r).
Proof. intros. exact (trans _ _ _ (plusGrow u r) (plusGrow (plus u r) r)). Qed.
Lemma cutInside : forall u r, box u r (cut u r).
Proof.
  intros. split.
  - apply (proj1 (cutAdj r _ _)). apply refl.
  - apply (proj2 (cutAdj r _ _)). apply twice.
Qed.
Lemma highInside : forall u r, box u r (plus u r).
Proof. intros. split; [apply twice | apply refl]. Qed.
Lemma pair_iff : forall u v r,
  (forall a b, box u r a -> box v r b -> lt b a) <-> lt (plus v (plus r r)) u.
Proof.
  intros u v r. split.
  - intro H. destruct (total u (plus v (plus r r))) as [J|J]; [|exact J].
    pose proof (H _ _ (cutInside u r) (highInside v r)) as K.
    rewrite <- assoc in J. apply (proj2 (cutAdj r _ _)) in J.
    exfalso. exact (strict _ (trans _ _ _ K J)).
  - intros K a b [H _] [_ J]. exact (score u v a b r H J K).
Qed.

(* At t the common past has length t. The selected symbol at t cannot
   be used as a hypothesis about the score at t. *)
Section Branch.
  Context {A : Type} (w h : P -> A) (ref approx : P -> A -> P).
  Context (err eta L delta G : P -> P) (reset : P -> bool).
  Fixpoint common (i : P) : Prop :=
    match i with z => True | s t => common t /\ h t = w t end.
  Fixpoint env (i : P) : P :=
    match i with
    | z => eta z
    | s t => if reset t then eta (s t) else plus (times (env t) (L t)) (delta t)
    end.
  Definition bound (t : P) := times (env t) (G t).
  Variable N : P.
  Hypothesis initial : le (err z) (eta z).
  Hypothesis gain : forall t, lt t N -> common t ->
    forall j, box (ref t j) (times (err t) (G t)) (approx t j).
  Hypothesis refGap : forall t, lt t N -> forall j, j <> w t ->
    lt (plus (ref t j) (plus (bound t) (bound t))) (ref t (w t)).
  Hypothesis chosen : forall t, lt t N -> common t ->
    forall j, le (approx t j) (approx t (h t)).
  Hypothesis follows : forall t, lt t N -> common (s t) ->
    le (err (s t))
       (if reset t then eta (s t) else plus (times (err t) (L t)) (delta t)).
  (* Decidable equality is supplied by the finite token representation. *)
  Variable equal : forall a b : A, {a=b}+{a<>b}.
  Lemma one : forall t, lt t N -> common t -> le (err t) (env t) -> h t = w t.
  Proof.
    intros t T C E. destruct (equal (h t) (w t)) as [H|H]; [exact H|].
    pose proof (scale _ _ (G t) E) as B.
    pose proof (proj1 (gain t T C (w t))) as W.
    pose proof (proj2 (gain t T C (h t))) as J.
    pose proof (score _ _ _ _ (bound t) (trans _ _ _ W (left _ _ B _))
                           (trans _ _ _ J (left _ _ B _)) (refGap t T _ H)) as K.
    exfalso. exact (strict _ (trans _ _ _ K (chosen t T C (w t)))).
  Qed.
  Theorem prefix : forall n, le n N -> common n /\ le (err n) (env n).
  Proof.
    induction n; intro T.
    - exact (conj I initial).
    - destruct (IHn (trans _ _ _ (lift n) T)) as [C E].
      pose proof (one n T C E) as W.
      assert (D : common (s n)) by exact (conj C W).
      split; [exact D|].
      apply (trans _ _ _ (follows n T D)).
      cbn [env]. destruct (reset n); [apply refl|].
      apply right. apply scale. exact E.
  Qed.
End Branch.

(* Independent reset-minimality argument. Good tests are downward closed.
   No classical comparisons are needed. *)
Lemma gapOrEq : forall x y, le x y -> x=y \/ lt x y.
Proof.
  induction x; intros y L; destruct y.
  - left. reflexivity.
  - right. exact I.
  - destruct L.
  - destruct (IHx y L) as [H|H].
    + left. rewrite H. reflexivity.
    + right. exact H.
Qed.
Definition pay (k : P) (d : bool) := if d then s k else k.
Definition pick (h r : P) (d : bool) := if d then h else r.
Definition dom (a b x y : P) := le a b /\ (a = b -> le x y).
Section Schedule.
  Variables (safe : P -> P -> bool) (floor : P -> P) (step : P -> P -> P) (r0 : P).
  Hypothesis start : le (floor z) r0.
  Hypothesis down : forall t x y, le x y -> safe t y = true -> safe t x = true.
  Hypothesis good : forall t, safe t (floor t) = true.
  Hypothesis order : forall t x y, le x y -> le (step t x) (step t y).
  Hypothesis minStep : forall t, le (floor (s t)) (step t (floor t)).
  Definition policy := P -> P -> bool.
  Definition lazyRule : policy := fun t x => negb (safe t x).
  Fixpoint rad (p : policy) (n : P) :=
    match n with
    | z => r0
    | s t => step t (pick (floor t) (rad p t) (p t (rad p t)))
    end.
  Fixpoint cost (p : policy) (n : P) :=
    match n with z => z | s t => pay (cost p t) (p t (rad p t)) end.
  Definition valid (p : policy) (t : P) :=
     safe t (pick (floor t) (rad p t) (p t (rad p t))) = true.
  Fixpoint ok (p : policy) (n : P) : Prop :=
    match n with z => True | s t => ok p t /\ valid p t end.
  Lemma lazyValid : forall n, ok lazyRule n.
  Proof.
    induction n; [exact I|]. split; [exact IHn|].
    unfold valid. unfold lazyRule at 2.
    destruct (safe n (rad lazyRule n)) eqn:H; [exact H|apply good].
  Qed.
  Lemma minRad : forall p n, le (floor n) (rad p n).
  Proof.
    intros p n. induction n; [exact start|]. cbn [rad].
    apply (trans _ _ _ (minStep n)). apply order.
    destruct (p n (rad p n)); [apply refl|exact IHn].
  Qed.
  Lemma localDom : forall t a b x y d,
    dom a b x y -> le (floor t) y -> safe t (pick (floor t) y d) = true ->
    dom (pay a (lazyRule t x)) (pay b d)
        (step t (pick (floor t) x (lazyRule t x))) (step t (pick (floor t) y d)).
  Proof.
    intros t a b x y d [A B] H V.
    unfold lazyRule. destruct (safe t x) eqn:S; destruct d; cbn [negb pay pick] in *.
    - split; [exact (trans _ _ _ A (lift b))|].
      intro E. rewrite E in A. destruct (strict b A).
    - split; [exact A|]. intro E. apply order. exact (B E).
    - split; [exact A|]. intro E. apply refl.
    - split; [|intro E; apply order; exact H].
      destruct (gapOrEq _ _ A) as [E|E]; [|exact E].
      pose proof (down t _ _ (B E) V) as K. rewrite S in K. discriminate K.
  Qed.
  Theorem optimal : forall p n, ok p n ->
        dom (cost lazyRule n) (cost p n) (rad lazyRule n) (rad p n).
  Proof.
    intros p n. induction n; intro F.
    - split; [apply refl|intro; apply refl].
    - destruct F as [A B]. cbn [cost rad].
      apply localDom; [apply IHn;exact A|apply minRad|exact B].
  Qed.
End Schedule.
End Replay.

Print Assumptions Replay.refl.
Print Assumptions Replay.trans.
Print Assumptions Replay.lift.
Print Assumptions Replay.strict.
Print Assumptions Replay.total.
Print Assumptions Replay.right.
Print Assumptions Replay.left.
Print Assumptions Replay.mono.
Print Assumptions Replay.assoc.
Print Assumptions Replay.succPlus.
Print Assumptions Replay.cancel.
Print Assumptions Replay.scale.
Print Assumptions Replay.score.
Print Assumptions Replay.cutAdj.
Print Assumptions Replay.plusGrow.
Print Assumptions Replay.twice.
Print Assumptions Replay.cutInside.
Print Assumptions Replay.highInside.
Print Assumptions Replay.pair_iff.
Print Assumptions Replay.one.
Print Assumptions Replay.prefix.
Print Assumptions Replay.gapOrEq.
Print Assumptions Replay.lazyValid.
Print Assumptions Replay.minRad.
Print Assumptions Replay.localDom.
Print Assumptions Replay.optimal.
