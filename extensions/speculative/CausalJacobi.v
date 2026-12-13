(* Jacobi updates of deterministic token choices for one fixed history.
   All rows in a round read the previous stream. The constraint on output
   row i < K excludes its own candidate and every later candidate. Nothing
   is required at i >= K. Statements about agreement and uniqueness are
   pointwise. Faithful caches, numerics and deterministic ties are outside
   this model, as are wall time, reset cost and acceptance probabilities. *)
From Coq Require Import PeanoNat.
Module CausalJacobi.

Definition Stream := nat -> nat.
Definition Rule := Stream -> Stream.

Definition Same (k : nat) (x y : Stream) : Prop :=
  forall i, i < k -> x i = y i.

Definition Strict (T : Rule) (K : nat) : Prop :=
  forall x y i, i < K -> Same i x y -> T x i = T y i.

Definition Fixed (T : Rule) (k : nat) (x : Stream) : Prop :=
  Same k (T x) x.

Fixpoint iterate (T : Rule) (n : nat) (x : Stream) : Stream :=
  match n with
  | 0 => x
  | S m => T (iterate T m x)
  end.

Theorem restrict (T : Rule) K r :
  Strict T K -> r <= K -> Strict T r.
Proof.
  intros h le a b i hi. apply h. exact (Nat.lt_le_trans i r K hi le).
Qed.

Theorem extend (T : Rule) K n x y :
  Strict T K -> n < K -> Same n x y -> Same (S n) (T x) (T y).
Proof.
  intros h lt p i hi. apply h.
  - exact (Nat.lt_le_trans i (S n) K hi lt).
  - intros j hj. apply p.
    exact (Nat.lt_le_trans j i n hj (proj1 (Nat.lt_succ_r i n) hi)).
Qed.

(* Induction in the number of parallel rounds. *)
Theorem common (T : Rule) K n (x y : Stream) :
  Strict T K -> n <= K -> Same n (iterate T n x) (iterate T n y).
Proof.
  intro h. induction n as [|n ih]; intro le.
  - intros i hi. exact (False_rect _ (Nat.nlt_0_r i hi)).
  - apply (extend T K n (iterate T n x) (iterate T n y) h le).
    apply ih. exact (Nat.le_trans n (S n) K (Nat.le_succ_diag_r n) le).
Qed.

(* Composition gives this equality without function extensionality. *)
Theorem commute (T : Rule) n (x : Stream) :
  iterate T n (T x) = T (iterate T n x).
Proof.
  induction n as [|n ih].
  - reflexivity.
  - exact (f_equal T ih).
Qed.

Theorem fixedAfter (T : Rule) K (seed : Stream) :
  Strict T K -> Fixed T K (iterate T K seed).
Proof.
  intros h i hi. rewrite <- (commute T K seed).
  exact (common T K K (T seed) seed h (Nat.le_refl K) i hi).
Qed.

Theorem stable (T : Rule) K (x : Stream) n :
  Strict T K -> Fixed T K x -> Same K (iterate T n x) x.
Proof.
  intros h f. induction n as [|n ih].
  - intros i _. reflexivity.
  - intros i hi. transitivity (T x i).
    + apply (h (iterate T n x) x i hi).
      intros j hj. apply ih. exact (Nat.lt_trans j i K hj hi).
    + exact (f i hi).
Qed.

Theorem unique (T : Rule) K x y :
  Strict T K -> Fixed T K x -> Fixed T K y -> Same K x y.
Proof.
  intros h fx fy i hi.
  transitivity (iterate T K x i).
  - symmetry. exact (stable T K x K h fx i hi).
  - transitivity (iterate T K y i).
    + exact (common T K K x y h (Nat.le_refl K) i hi).
    + exact (stable T K y K h fy i hi).
Qed.

(* This comparison is restricted to the published rows of the same map. *)
Theorem prefixCriterion (T : Rule) K r (seed z : Stream) :
  Strict T K -> r <= K -> (Fixed T r z <-> Same r z (iterate T K seed)).
Proof.
  intros h le. pose proof (fixedAfter T K seed h) as fixed. split.
  - intro ok. apply (unique T r z (iterate T K seed) (restrict T K r h le) ok).
    intros i hi. apply fixed. exact (Nat.lt_le_trans i r K hi le).
  - intros p i hi. pose proof (Nat.lt_le_trans i r K hi le) as bound.
    transitivity (T (iterate T K seed) i).
    + apply (h z (iterate T K seed) i bound).
      intros j hj. apply p. exact (Nat.lt_trans j i r hj hi).
    + transitivity (iterate T K seed i).
      * exact (fixed i bound).
      * symmetry. exact (p i hi).
Qed.

Theorem convergence (T : Rule) K (seed : Stream) :
  Strict T K ->
  let point := iterate T K seed in
  Fixed T K point /\ (forall z, Same K point (iterate T K z)) /\
  (forall z, Fixed T K z -> Same K point z).
Proof.
  intros h point. split.
  - exact (fixedAfter T K seed h).
  - split.
    + intro z. exact (common T K K seed z h (Nat.le_refl K)).
    + intros z f. exact (unique T K point z h (fixedAfter T K seed h) f).
Qed.

Definition shift (z : Stream) : Stream :=
  fun i => match i with 0 => 1 | S j => z j end.

Definition zeros : Stream := fun _ => 0.

Theorem shiftStrict K : Strict shift K.
Proof.
  intros a b [|i] _ p.
  - reflexivity.
  - exact (p i (Nat.lt_succ_diag_r i)).
Qed.

Theorem frontier n :
  iterate shift n zeros n = 0 /\ shift (iterate shift n zeros) n = 1.
Proof.
  induction n as [|n ih].
  - split; reflexivity.
  - exact ih.
Qed.

(* For each n < K, the next round still changes row n. Two initial
   streams differ at this row after the same number of rounds. *)
Theorem tight n K :
  n < K -> ~ Fixed shift K (iterate shift n zeros) /\
           ~ Same K (iterate shift n zeros) (iterate shift n (shift zeros)).
Proof.
  intro lt. destruct (frontier n) as [a b].
  assert (diff : shift (iterate shift n zeros) n <> iterate shift n zeros n).
  { rewrite b, a. discriminate. }
  split.
  - intro f. exact (diff (f n lt)).
  - intro p. apply diff. rewrite <- (commute shift n zeros).
    symmetry. exact (p n lt).
Qed.

Theorem localOnly :
  let z := iterate shift 1 zeros in
  Strict shift 2 /\ Fixed shift 1 z /\ ~ Fixed shift 2 z /\
  z 0 = 1 /\ z 1 = 0 /\ shift z 1 = 1.
Proof.
  intro z. split. exact (shiftStrict 2).
  split. exact (fixedAfter shift 1 zeros (shiftStrict 1)).
  split. exact (proj1 (tight 1 2 (Nat.lt_succ_diag_r 1))).
  repeat split.
Qed.

(* A diagonal dependency obeys a no-future mask yet need not converge
   to a result shared by different initial streams. *)
Definition Masked (T : Rule) (K : nat) : Prop :=
  forall x y i, i < K -> Same (S i) x y -> T x i = T y i.

Theorem diagonalCounterexample :
  let T : Rule := fun z => z in
  Masked T 1 /\ ~ Strict T 1 /\ Fixed T 1 zeros /\ Fixed T 1 (shift zeros) /\
  ~ Same 1 zeros (shift zeros).
Proof.
  intro T. assert (empty : Same 0 zeros (shift zeros)).
  { intros i hi. exact (False_rect _ (Nat.nlt_0_r i hi)). }
  split. { intros a b i _ p. exact (p i (Nat.lt_succ_diag_r i)). }
  split. { intro h. specialize (h zeros (shift zeros) 0 (Nat.lt_succ_diag_r 0) empty).
           discriminate. }
  split. { intros i _. reflexivity. }
  split. { intros i _. reflexivity. }
  intro p. specialize (p 0 (Nat.lt_succ_diag_r 0)). discriminate.
Qed.

End CausalJacobi.

Print Assumptions CausalJacobi.restrict.
Print Assumptions CausalJacobi.extend.
Print Assumptions CausalJacobi.common.
Print Assumptions CausalJacobi.commute.
Print Assumptions CausalJacobi.fixedAfter.
Print Assumptions CausalJacobi.stable.
Print Assumptions CausalJacobi.unique.
Print Assumptions CausalJacobi.prefixCriterion.
Print Assumptions CausalJacobi.convergence.
Print Assumptions CausalJacobi.shiftStrict.
Print Assumptions CausalJacobi.frontier.
Print Assumptions CausalJacobi.tight.
Print Assumptions CausalJacobi.localOnly.
Print Assumptions CausalJacobi.diagonalCounterexample.
