(* Independent constructive finite-interval proof.
   Endpoints and cardinalities use Coq's Peano nat (O and S).  The executable
   comparison and scan are structural recursions.  No arithmetic decision
   procedure, classical choice, axiom, or admitted proof is used.
   Intervals are closed [lo,hi], nonempty, and supplied in nondecreasing
   order of hi.  Standard constructive list lemmas are used for cardinality.
*)
From Coq Require Import List Arith.PeanoNat.
Import ListNotations.

Module GreedyPiercing.

Fixpoint leq (a b : nat) : bool :=
  match a, b with
  | O, _ => true
  | S _, O => false
  | S x, S y => leq x y
  end.

Lemma leq_true : forall a b, leq a b = true -> a <= b.
Proof.
  induction a as [|a IH]; intros b H.
  - apply Nat.le_0_l.
  - destruct b as [|b]; [discriminate H|].
    apply le_n_S. apply IH. exact H.
Qed.
Print Assumptions leq_true.

Lemma leq_false : forall a b, leq a b = false -> b < a.
Proof.
  induction a as [|a IH]; intros b H.
  - discriminate H.
  - destruct b as [|b].
    + change (S O <= S a). apply le_n_S. apply Nat.le_0_l.
    + change (S (S b) <= S a). apply le_n_S. apply IH. exact H.
Qed.
Print Assumptions leq_false.

Record interval : Set := mkInterval { lo : nat; hi : nat }.
Definition Hit (p : nat) (i : interval) : Prop := lo i <= p /\ p <= hi i.
Definition Valid (xs : list interval) : Prop :=
  forall i, In i xs -> lo i <= hi i.

Fixpoint Ordered (xs : list interval) : Prop :=
  match xs with
  | [] => True
  | i :: rest => (forall j, In j rest -> hi i <= hi j) /\ Ordered rest
  end.

Definition Covers (points : list nat) (xs : list interval) : Prop :=
  forall i, In i xs -> exists p, In p points /\ Hit p i.

(* A selected interval witnesses each output point.  Keeping that witness
   exposes the disjoint-interval lower bound independently of the algorithm. *)
Fixpoint scan (last : option nat) (xs : list interval) : list interval :=
  match xs with
  | [] => []
  | i :: rest =>
    match last with
    | None => i :: scan (Some (hi i)) rest
    | Some p => if leq (lo i) p then scan (Some p) rest
                else i :: scan (Some (hi i)) rest
    end
  end.

Definition greedy (xs : list interval) : list nat := map hi (scan None xs).
Definition withLast (last : option nat) (points : list nat) : list nat :=
  match last with None => points | Some p => p :: points end.

Fixpoint Separated (xs : list interval) : Prop :=
  match xs with
  | [] => True
  | i :: rest => (forall j, In j rest -> hi i < lo j) /\ Separated rest
  end.

Lemma valid_tail : forall i xs, Valid (i :: xs) -> Valid xs.
Proof.
  intros i xs H j Hj. apply H. right. exact Hj.
Qed.
Print Assumptions valid_tail.

Lemma scan_incl : forall xs last, incl (scan last xs) xs.
Proof.
  induction xs as [|i xs IH]; intros last j Hj.
  - exact Hj.
  - destruct last as [p|]; cbn in Hj.
    + destruct (leq (lo i) p) eqn:bit.
      * right. exact (IH (Some p) j Hj).
      * destruct Hj as [Hj|Hj].
        -- left. exact Hj.
        -- right. exact (IH (Some (hi i)) j Hj).
    + destruct Hj as [Hj|Hj].
      * left. exact Hj.
      * right. exact (IH (Some (hi i)) j Hj).
Qed.
Print Assumptions scan_incl.

Lemma scan_above : forall xs, Valid xs -> forall p j,
    In j (scan (Some p) xs) -> p < lo j.
Proof.
  induction xs as [|i xs IH]; intros Hvalid p j Hj.
  - exact (False_rect _ Hj).
  - cbn in Hj. destruct (leq (lo i) p) eqn:bit.
    + exact (IH (valid_tail i xs Hvalid) p j Hj).
    + assert (low : p < lo i) by (apply leq_false; exact bit).
      destruct Hj as [Hj|Hj].
      * subst j. exact low.
      * apply (Nat.lt_trans p (hi i) (lo j)).
        -- exact (Nat.lt_le_trans p (lo i) (hi i) low (Hvalid i (or_introl eq_refl))).
        -- exact (IH (valid_tail i xs Hvalid) (hi i) j Hj).
Qed.
Print Assumptions scan_above.

Lemma scan_separated : forall xs, Valid xs -> forall last,
    Separated (scan last xs).
Proof.
  induction xs as [|i xs IH]; intros Hvalid last.
  - exact I.
  - destruct last as [p|]; cbn.
    + destruct (leq (lo i) p) eqn:bit.
      * exact (IH (valid_tail i xs Hvalid) (Some p)).
      * split.
        -- exact (scan_above xs (valid_tail i xs Hvalid) (hi i)).
        -- exact (IH (valid_tail i xs Hvalid) (Some (hi i))).
    + split.
      * exact (scan_above xs (valid_tail i xs Hvalid) (hi i)).
      * exact (IH (valid_tail i xs Hvalid) (Some (hi i))).
Qed.
Print Assumptions scan_separated.

Lemma covers_weaken : forall points more xs,
    incl points more -> Covers points xs -> Covers more xs.
Proof.
  intros points more xs sub cover i Hi.
  destruct (cover i Hi) as [p [Hp Hhit]].
  exists p. split; [exact (sub p Hp)|exact Hhit].
Qed.
Print Assumptions covers_weaken.

(* The last chosen endpoint is no larger than all remaining right endpoints.
   Therefore a positive lower-endpoint test really means the interval is hit. *)
Lemma scan_covers : forall xs, Valid xs -> Ordered xs -> forall last,
    (forall p, last = Some p -> forall i, In i xs -> p <= hi i) ->
    Covers (withLast last (map hi (scan last xs))) xs.
Proof.
  induction xs as [|i xs IH]; intros Hvalid Horder last Hlast.
  - intros j Hj. destruct Hj.
  - destruct Horder as [Hright Horder].
    assert (Htail : Valid xs) by (exact (valid_tail i xs Hvalid)).
    assert (Hself : Hit (hi i) i).
    { split; [exact (Hvalid i (or_introl eq_refl))|apply Nat.le_refl]. }
    assert (Hnext : Covers (hi i :: map hi (scan (Some (hi i)) xs)) xs).
    { apply (IH Htail Horder (Some (hi i))).
      intros p Heq j Hj. inversion Heq. subst p. exact (Hright j Hj). }
    destruct last as [p|].
    + cbn. destruct (leq (lo i) p) eqn:bit.
      * assert (Hprior : Covers (p :: map hi (scan (Some p) xs)) xs).
        { apply (IH Htail Horder (Some p)).
          intros q Heq j Hj. exact (Hlast q Heq j (or_intror Hj)). }
        intros j Hj. destruct Hj as [Hj|Hj].
        -- subst j. exists p. split; [left; reflexivity|]. split.
           ++ apply leq_true. exact bit.
           ++ exact (Hlast p eq_refl i (or_introl eq_refl)).
        -- exact (Hprior j Hj).
      * intros j Hj. destruct Hj as [Hj|Hj].
        -- subst j. exists (hi i). split; [right; left; reflexivity|exact Hself].
        -- destruct (Hnext j Hj) as [q [Hq Hhit]].
           exists q. split; [right; exact Hq|exact Hhit].
    + cbn. intros j Hj. destruct Hj as [Hj|Hj].
      * subst j. exists (hi i). split; [left; reflexivity|exact Hself].
      * exact (Hnext j Hj).
Qed.
Print Assumptions scan_covers.

Lemma greedy_covers : forall xs, Valid xs -> Ordered xs -> Covers (greedy xs) xs.
Proof.
  intros xs Hvalid Horder. apply (scan_covers xs Hvalid Horder None).
  intros p H. discriminate H.
Qed.
Print Assumptions greedy_covers.

(* Constructive finite witness selection: induction over the finite interval
   list produces witnesses in Prop; no choice principle is needed. *)
Lemma finite_witnesses : forall xs points, Covers points xs ->
    exists witnesses, Forall2 (fun i p => Hit p i) xs witnesses /\ incl witnesses points.
Proof.
  induction xs as [|i xs IH]; intros points Hcover.
  - exists []. split; [constructor|]. intros p Hp. destruct Hp.
  - destruct (Hcover i (or_introl eq_refl)) as [p [Hp Hhit]].
    assert (Htail : Covers points xs).
    { intros j Hj. exact (Hcover j (or_intror Hj)). }
    destruct (IH points Htail) as [rest [Hmatches Hincl]].
    exists (p :: rest). split.
    + constructor; [exact Hhit|exact Hmatches].
    + intros q Hq. destruct Hq as [Hq|Hq].
      * subst q. exact Hp.
      * exact (Hincl q Hq).
Qed.
Print Assumptions finite_witnesses.

Lemma matching_lengths : forall xs points,
    Forall2 (fun i p => Hit p i) xs points -> length xs = length points.
Proof.
  intros xs points H. induction H; cbn; [reflexivity|].
  exact (f_equal S IHForall2).
Qed.
Print Assumptions matching_lengths.

Lemma matching_point : forall xs points,
    Forall2 (fun i p => Hit p i) xs points ->
    forall p, In p points -> exists i, In i xs /\ Hit p i.
Proof.
  intros xs points H. induction H; intros p Hp.
  - destruct Hp.
  - destruct Hp as [Hp|Hp].
    + subst p. exists x. split; [left; reflexivity|exact H].
    + destruct (IHForall2 p Hp) as [i [Hi Hhit]].
      exists i. split; [right; exact Hi|exact Hhit].
Qed.
Print Assumptions matching_point.

Lemma separated_witnesses_nodup : forall xs points,
    Forall2 (fun i p => Hit p i) xs points -> Separated xs -> NoDup points.
Proof.
  intros xs points Hmatches. induction Hmatches; intro Hsep.
  - constructor.
  - destruct Hsep as [Hbefore Hsep]. constructor.
    + intro Hin.
      destruct (matching_point _ _ Hmatches y Hin) as [j [Hj Hhit]].
      assert (impossible : hi x < hi x).
      { apply (Nat.lt_le_trans (hi x) (lo j) (hi x)).
        - exact (Hbefore j Hj).
        - exact (Nat.le_trans (lo j) y (hi x) (proj1 Hhit) (proj2 H)). }
      exact (Nat.lt_irrefl (hi x) impossible).
    + exact (IHHmatches Hsep).
Qed.
Print Assumptions separated_witnesses_nodup.

(* Pairwise separated closed intervals require pairwise distinct covering
   points.  Competitor lists may contain duplicates; their length is still
   a valid upper count for the distinct witness sublist. *)
Theorem disjoint_interval_lower_bound : forall xs points,
    Separated xs -> Covers points xs -> length xs <= length points.
Proof.
  intros xs points Hsep Hcover.
  destruct (finite_witnesses xs points Hcover) as [witnesses [Hmatches Hincl]].
  rewrite (matching_lengths xs witnesses Hmatches).
  apply NoDup_incl_length.
  - exact (separated_witnesses_nodup xs witnesses Hmatches Hsep).
  - exact Hincl.
Qed.
Print Assumptions disjoint_interval_lower_bound.

Theorem right_endpoint_greedy_optimal : forall xs,
    Valid xs -> Ordered xs ->
    Covers (greedy xs) xs /\
    forall points, Covers points xs -> length (greedy xs) <= length points.
Proof.
  intros xs Hvalid Horder. split.
  - exact (greedy_covers xs Hvalid Horder).
  - intros points Hcover. unfold greedy. rewrite map_length.
    apply (disjoint_interval_lower_bound (scan None xs) points).
    + exact (scan_separated xs Hvalid None).
    + intros i Hi. exact (Hcover i (scan_incl xs None i Hi)).
Qed.
Print Assumptions right_endpoint_greedy_optimal.

Definition sample : list interval :=
  [mkInterval 0 2; mkInterval 1 3; mkInterval 3 5; mkInterval 5 6].

Example sample_right_endpoints : greedy sample = [2;5].
Proof. reflexivity. Qed.
Print Assumptions sample_right_endpoints.

Example sample_selected_count : length (greedy sample) = 2.
Proof. reflexivity. Qed.
Print Assumptions sample_selected_count.

End GreedyPiercing.
