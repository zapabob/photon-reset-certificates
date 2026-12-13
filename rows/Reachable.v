(* At time t, 0 means no reset, and S s codes a last reset at s.
   A minimum must be attained by a schedule feasible at EVERY time.
   Merely minimizing the entries of the individual row would not suffice. *)

Module Reachable.
Section Schedules.

Variable P : Type.
Variable inc : P -> P -> Prop.
Variable last : P -> nat -> nat.
Variable A : nat -> nat -> Prop.
Variable m : nat -> nat.

Definition F (p : P) : Prop := forall t, A t (last p t).
Definition Upward : Prop := forall p q, inc p q -> F p -> F q.
Definition Suffix : Prop := forall t j, m t <= j <= S t -> A t j.

Hypothesis bounded : forall p t, last p t <= S t.
Hypothesis monotone : forall p q, inc p q -> forall t, last p t <= last q t.
Hypothesis insert : forall p t j, last p t < j <= S t ->
  exists q, inc p q /\ last q t = j.
Hypothesis attained : forall t, exists p, F p /\ last p t = m t.
Hypothesis lower : forall p, F p -> forall t, m t <= last p t.

Theorem upward_iff_suffix : Upward <-> Suffix.
Proof.
  split.
  - intros up t j [lo hi].
    destruct (attained t) as [p [fp eq]].
    destruct lo as [|k le].
    + rewrite <- eq. exact (fp t).
    + assert (strict : last p t < S k).
      { clear hi. rewrite eq. unfold lt.
        induction le as [|b ab ih].
        - exact (le_n _).
        - exact (le_S _ _ ih). }
      destruct (insert p t (S k) (conj strict hi)) as [q [pq hit]].
      rewrite <- hit. exact (up p q pq fp t).
  - intros row p q pq fp t. apply row. split.
    + pose proof (lower p fp t) as lo.
      pose proof (monotone p q pq t) as hi.
      induction hi as [|k le ih].
      * exact lo.
      * exact (le_S _ _ ih).
    + exact (bounded q t).
Qed.

(* For upward closure, obtain the premise by [proj1 upward_iff_suffix]. *)
Theorem feasible_iff_last : Suffix -> forall p, F p <-> forall t, m t <= last p t.
Proof.
  intros row p. split.
  - exact (lower p).
  - intros thresholds t. exact (row t (last p t) (conj (thresholds t) (bounded p t))).
Qed.

End Schedules.
End Reachable.

Print Assumptions Reachable.upward_iff_suffix.
Print Assumptions Reachable.feasible_iff_last.
