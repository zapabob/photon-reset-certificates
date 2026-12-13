(* Semantic transfer of optimum witnesses. The caller supplies stable
   ordered identifiers. No hypothesis makes a hash function injective. *)
From Coq Require Import List PeanoNat.
Require Placement.
Import ListNotations.
Module Reuse.
Module P := Placement.Placement.

Record problem (X : Type) := {
  ids : list nat;
  allowed : X -> Prop;
  value : X -> nat
}.
Arguments ids {X} _.
Arguments allowed {X} _ _.
Arguments value {X} _ _.

Definition certified {X} (m : problem X) labels a bound :=
  labels = ids m /\ allowed m a /\ value m a = bound /\
  forall y, allowed m y -> value m y <= bound.

Definition same {X} (m n : problem X) :=
  ids m = ids n /\ (forall y, allowed m y <-> allowed n y) /\
  forall y, allowed m y -> value m y = value n y.

Section Transfer.
Context {X : Type}.
Variables old next : problem X.
Variables labels : list nat.
Variable x : X.
Variable b : nat.

Theorem transport : same old next -> certified old labels x b -> certified next labels x b.
Proof.
  intros [names [domain eq]] [named [feasible [attained upper]]].
  split. exact (eq_trans named names).
  split. exact (proj1 (domain x) feasible).
  split. exact (eq_trans (eq_sym (eq x feasible)) attained).
  intros y hy. apply (proj2 (domain y)) in hy.
  rewrite <- (eq y hy). exact (upper y hy).
Qed.

Theorem restricted_reuse : certified old labels x b ->
  ids old = ids next -> allowed next x -> (forall y, allowed next y -> allowed old y) ->
  (forall y, allowed next y -> value next y + value old x <= value old y + value next x) ->
  certified next labels x (value next x).
Proof.
  intros [named [_ [attained upper]]] names keep subset rel.
  split. exact (eq_trans named names). split. exact keep. split. reflexivity.
  intros y hy. specialize (upper y (subset y hy)).
  rewrite <- attained in upper.
  apply P.cancel with (value old x). eapply Nat.le_trans.
  - exact (rel y hy).
  - rewrite (Nat.add_comm (value next x) (value old x)).
    exact (proj1 (Nat.add_le_mono_r _ _ _) upper).
Qed.
End Transfer.

Theorem exact_reuse {X} (old next : problem X) labels x b :
  same old next -> (certified old labels x b <-> certified next labels x b).
Proof.
  intro h. split. exact (transport old next labels x b h).
  apply (transport next old labels x b).
  destruct h as [names [dom eq]]. split. symmetry. exact names. split.
  - intro y. symmetry. apply dom.
  - intros y hy. symmetry. exact (eq y (proj2 (dom y) hy)).
Qed.

Definition revised {X} (m : problem X) t :=
  {| ids := ids m; allowed := allowed m; value := t |}.

(* Independent closed score intervals on the current feasible set.
   A tie is sufficient for retaining a maximizing placement. *)
Theorem robust_iff {X} (m : problem X) (x : X) (lo hi : X -> nat)
    (dec : forall y : X, {y = x} + {y <> x}) :
  allowed m x -> (forall y, allowed m y -> lo y <= hi y) ->
  ((forall t : X -> nat, (forall y, allowed m y -> lo y <= t y <= hi y) ->
       certified (revised m t) (ids m) x (t x)) <->
   (forall y, allowed m y -> y <> x -> hi y <= lo x)).
Proof.
  intros keep consistent. split.
  - intros all y hy ne.
    set (corner := fun z : X => if dec z then lo z else hi z).
    assert (ok : forall z, allowed m z -> lo z <= corner z <= hi z).
    { intros z hz. unfold corner. destruct (dec z).
      - split. exact (le_n _). exact (consistent z hz).
      - split. exact (consistent z hz). exact (le_n _). }
    destruct (all corner ok) as [_ [_ [_ upper]]].
    specialize (upper y hy). change (corner y <= corner x) in upper.
    unfold corner in upper. destruct (dec y), (dec x); congruence.
  - intros sep t between. split. reflexivity. split. exact keep. split. reflexivity.
    intros y hy. change (t y <= t x).
    destruct (dec y) as [e|ne].
    + subst. exact (le_n _).
    + exact (Nat.le_trans _ _ _ (proj2 (between y hy))
        (Nat.le_trans _ _ _ (sep y hy ne) (proj1 (between x keep)))).
Qed.

Record plan := { tiers : list P.tier; gpuSize : nat; ramSize : nat;
                 gpuGain : nat; ramGain : nat }.

Definition model labels items G R H F : problem plan :=
  {| ids := labels;
     allowed := fun a => NoDup labels /\ length labels = length items /\
       P.place items (tiers a) (gpuSize a) (ramSize a) (gpuGain a) (ramGain a) /\
       gpuSize a <= G /\ ramSize a <= R;
     value := fun a => P.score H F (gpuGain a) (ramGain a) |}.

Definition ceiling items G H F := H * P.total P.gain items + F * P.dp items G.

Theorem revalidate labels items G R H F a :
  allowed (model labels items G R H F) a ->
  P.score H F (gpuGain a) (ramGain a) = ceiling items G H F ->
  certified (model labels items G R H F) labels a (ceiling items G H F).
Proof.
  intros feasible attained. split. reflexivity. split. exact feasible. split. exact attained.
  intros y [_ [_ [layout [gpuFits _]]]].
  destruct (P.project _ _ _ _ _ _ layout) as [[bits sub] bound].
  change (P.score H F (gpuGain y) (ramGain y) <= ceiling items G H F).
  unfold ceiling. rewrite P.decompose. apply Nat.add_le_mono.
  - exact (P.scale _ _ _ bound).
  - exact (P.scale _ _ _ (P.dp_bound _ _ _ _ _ sub gpuFits)).
Qed.

Theorem first_plan labels items G R H F mask w :
  NoDup labels -> length labels = length items ->
  P.pick items mask w (P.dp items G) -> w <= G -> P.total P.size items <= w + R ->
  exists r u, certified (model labels items G R H F) labels
    {| tiers := P.complete mask; gpuSize := w; ramSize := r;
       gpuGain := P.dp items G; ramGain := u |} (ceiling items G H F).
Proof.
  intros distinct aligned winner fit room.
  destruct (P.two_tier_optimal items mask w G H F R winner fit room)
    as [r [u [layout [gpu [ram [eq _]]]]]].
  exists r, u. apply revalidate.
  - exact (conj distinct (conj aligned (conj layout (conj gpu ram)))).
  - exact eq.
Qed.

Definition toy names (feasible : bool -> Prop) second :=
  {| ids := names; allowed := feasible; value := fun y => if y then second else 2 |}.
Definition key (m : problem bool) := length (ids m).
Definition base := toy [0;1] (fun _ => True) 1.
Definition raised := toy [0;1] (fun _ => True) 3.

Theorem base_winner : certified base [0;1] false 2.
Proof.
  split. reflexivity. split. exact I. split. reflexivity.
  intros y _. destruct y. exact (le_S _ _ (le_n _)). exact (le_n _).
Qed.

Theorem rival_wins : ~ certified raised [0;1] false 2.
Proof. intros [_ [_ [_ upper]]]. exact (Nat.nle_succ_diag_l 2 (upper true I)). Qed.

Theorem reordered :
  let perm := toy [1;0] (fun _ => True) 1 in
  certified base [0;1] false 2 /\ key base = key perm /\
  (forall y, allowed base y <-> allowed perm y) /\
  (forall y, value base y = value perm y) /\ ~ certified perm [0;1] false 2.
Proof.
  intro perm. split. exact base_winner. split. reflexivity.
  split. intro y. reflexivity. split. intro y. reflexivity.
  intros [h _]. discriminate h.
Qed.

Theorem larger_set :
  let small := toy [0;1] (fun y => y = false) 3 in
  certified small [0;1] false 2 /\ ids small = ids raised /\
  (forall y, value small y = value raised y) /\ allowed raised false /\
  ~ certified raised [0;1] false 2.
Proof.
  intro small. split.
  - split. reflexivity. split. reflexivity. split. reflexivity.
    intros y hy. change (y = false) in hy. subst. exact (le_n _).
  - split. reflexivity. split. intro y. reflexivity. split. exact I. exact rival_wins.
Qed.

Theorem score_drift :
  certified base [0;1] false 2 /\ ids base = ids raised /\ key base = key raised /\
  (forall y, allowed base y <-> allowed raised y) /\ value base false = value raised false /\
  ~ certified raised [0;1] false 2.
Proof.
  split. exact base_winner. split. reflexivity. split. reflexivity.
  split. intro y. reflexivity. split. reflexivity. exact rival_wins.
Qed.

Theorem changed_plan :
  same base base /\ certified base [0;1] false 2 /\ ~ certified base [0;1] true 1.
Proof.
  split.
  - split. reflexivity. split. intro y. reflexivity. intros y _. reflexivity.
  - split. exact base_winner. intros [_ [_ [_ upper]]].
    exact (Nat.nle_succ_diag_l 1 (upper false I)).
Qed.
End Reuse.

Print Assumptions Reuse.transport.
Print Assumptions Reuse.restricted_reuse.
Print Assumptions Reuse.exact_reuse.
Print Assumptions Reuse.robust_iff.
Print Assumptions Reuse.revalidate.
Print Assumptions Reuse.first_plan.
Print Assumptions Reuse.base_winner.
Print Assumptions Reuse.rival_wins.
Print Assumptions Reuse.reordered.
Print Assumptions Reuse.larger_set.
Print Assumptions Reuse.score_drift.
Print Assumptions Reuse.changed_plan.
