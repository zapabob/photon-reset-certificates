(* Closed real intervals are compact for arbitrary indexed open covers.
   The only completeness result used is Raxioms.completeness, the
   least-upper-bound principle for inhabited bounded sets of reals.
   A finite subfamily is witnessed by a list of original indices.
   The assumption reports below include dependencies of standard R. *)

From Coq Require Import Reals.Rdefinitions Reals.Raxioms Reals.RIneq
  Lists.List Logic.Classical_Prop.
Open Scope R_scope.

Module RealCover.

Definition segment (a b x : R) : Prop := a <= x /\ x <= b.
Definition interval (l r x : R) : Prop := l < x /\ x < r.
Definition is_open (V : R -> Prop) : Prop :=
  forall x, V x -> exists l r, interval l r x /\
    forall y, interval l r y -> V y.

(* Density by the midpoint, independently of compactness. *)
Lemma between : forall x y : R, x < y -> exists z, interval x y z.
Proof.
  intros x y xy. exists ((x + y) / 2). split.
  - apply (Rmult_lt_reg_l 2 _ _ Rlt_0_2).
    rewrite (double x), (double ((x + y) / 2)), <- (double_var (x + y)).
    exact (Rplus_lt_compat_l x x y xy).
  - apply (Rmult_lt_reg_l 2 _ _ Rlt_0_2).
    rewrite (double y), (double ((x + y) / 2)), <- (double_var (x + y)).
    exact (Rplus_lt_compat_r y x y xy).
Qed.

Section Indexed.
Variable Index : Type.
Variable U : Index -> R -> Prop.

Definition covers (a b : R) : Prop :=
  forall x, segment a b x -> exists i, U i x.

Definition finite_on (a b : R) : Prop :=
  exists ids : list Index, forall x, segment a b x ->
    exists i, In i ids /\ U i x.

Lemma singleton : forall a, (exists i, U i a) -> finite_on a a.
Proof.
  intros a [i at_a]. exists (i :: nil).
  intros x [ax xa]. rewrite (Rle_antisym x a xa ax).
  exists i. split. left. reflexivity. exact at_a.
Qed.

(* The old list covers up to x. One additional index covers (x,y]. *)
Lemma extend : forall (a x y l r : R) (i : Index),
    finite_on a x -> l < x -> y < r ->
    (forall z, interval l r z -> U i z) -> finite_on a y.
Proof.
  intros a x y l r i [ids old] lx yr fresh.
  exists (i :: ids). intros z [az zy].
  destruct (Rlt_le_dec x z) as [xz|zx].
  - exists i. split.
    + left. reflexivity.
    + apply fresh. split.
      * exact (Rlt_trans l x z lx xz).
      * exact (Rle_lt_trans z y r zy yr).
  - destruct (old z (conj az zx)) as [j [member at_z]].
    exists j. split. right. exact member. exact at_z.
Qed.

(* If [a,b] had no finite subcover, the left edge of an open
   neighborhood of the supremum would itself be an upper bound.
   This argument gives double negation before any appeal to NNPP. *)
Theorem finite_subcover_nn : forall a b, a <= b ->
    (forall i, is_open (U i)) -> covers a b -> ~ ~ finite_on a b.
Proof.
  intros a b ab opened full impossible.
  set (S := fun x => segment a b x /\ finite_on a x).
  assert (start : S a).
  { split.
    - exact (conj (Rle_refl a) ab).
    - apply singleton. exact (full a (conj (Rle_refl a) ab)). }
  assert (cap : is_upper_bound S b).
  { intros x [[_ xb] _]. exact xb. }
  destruct (completeness S (ex_intro _ b cap) (ex_intro _ a start))
    as [s [upper least]].
  assert (inside : segment a b s).
  { exact (conj (upper a start) (least b cap)). }
  destruct (full s inside) as [i at_s].
  destruct (opened i s at_s) as [l [r [[ls sr] local]]].
  apply (Rlt_not_le s l ls). apply least.
  intros x [[ax xb] prefix]. apply Rnot_lt_le. intro lx.
  destruct (Rlt_le_dec b r) as [br|rb].
  - apply impossible. exact (extend a x b l r i prefix lx br local).
  - destruct (between s r sr) as [z [sz zr]].
    apply (Rlt_not_le z s sz). apply upper. split.
    + split.
      * exact (Rle_trans a s z (proj1 inside) (Rlt_le s z sz)).
      * exact (Rle_trans z r b (Rlt_le z r zr) rb).
    + exact (extend a x z l r i prefix lx zr local).
Qed.

(* The positive existence statement is in Prop. Classical double-negation
   elimination is used here explicitly. No indices are chosen globally. *)
Theorem finite_subcover : forall a b, a <= b ->
    (forall i, is_open (U i)) -> covers a b ->
    exists ids : list Index, forall x, segment a b x ->
      exists i, In i ids /\ U i x.
Proof.
  intros a b ab opened full.
  exact (Classical_Prop.NNPP (finite_on a b)
    (finite_subcover_nn a b ab opened full)).
Qed.
End Indexed.

(* A concrete family of open intervals with arbitrary index type.
   Its members may be redundant. Repeated indices in a finite list
   do not change the represented union. *)
Theorem open_interval_subcover :
  forall (Index : Type) (l r : Index -> R) (a b : R), a <= b ->
    (forall x, a <= x -> x <= b -> exists i, l i < x /\ x < r i) ->
    exists ids : list Index, forall x, a <= x -> x <= b ->
      exists i, In i ids /\ l i < x /\ x < r i.
Proof.
  intros Index l r a b ab full.
  set (U := fun i => interval (l i) (r i)).
  assert (opened : forall i, is_open (U i)).
  { intros i x member. exists (l i), (r i). split.
    - exact member.
    - intros y hy. exact hy. }
  assert (covered : covers Index U a b).
  { intros x [ax xb]. exact (full x ax xb). }
  destruct (finite_subcover Index U a b ab opened covered) as [ids ok].
  exists ids. intros x ax xb. exact (ok x (conj ax xb)).
Qed.

End RealCover.

Print Assumptions RealCover.between.
Print Assumptions RealCover.singleton.
Print Assumptions RealCover.extend.
Print Assumptions RealCover.finite_subcover_nn.
Print Assumptions RealCover.finite_subcover.
Print Assumptions RealCover.open_interval_subcover.
