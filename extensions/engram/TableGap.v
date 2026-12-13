(* One fixed prefix. Compare final scores on a common natural-number
   scale and offset. The state change takes z to y, and the table change
   takes y to q at the same approximate state. Bounds on those scores
   must be established separately for any concrete implementation. *)
From Coq Require Import PeanoNat.
Module TableGap.

Definition Within {V : Type} (z y : V -> nat) (a : nat) : Prop :=
  forall i, z i <= y i + a /\ y i <= z i + a.

Definition Wins {V : Type} (z : V -> nat) (w : V) : Prop :=
  forall j, j <> w -> z j < z w.

Definition Margin {V : Type} (z : V -> nat) (w : V) (d : nat) : Prop :=
  forall j, j <> w -> z j + 2 * d < z w.

Theorem compose {V : Type} {z y q : V -> nat} {a b : nat} :
  Within z y a -> Within y q b -> Within z q (a + b).
Proof.
  intros zy yq i. destruct (zy i) as [u u']. destruct (yq i) as [v v'].
  split.
  - rewrite (Nat.add_comm a b), Nat.add_assoc.
    eapply Nat.le_trans. exact u. apply Nat.add_le_mono_r. exact v.
  - rewrite Nat.add_assoc.
    eapply Nat.le_trans. exact v'. apply Nat.add_le_mono_r. exact u'.
Qed.

Theorem preserve {V : Type} {z y q : V -> nat} {a b : nat} {w : V} :
  Within z y a -> Within y q b -> Margin z w (a + b) -> Wins q w.
Proof.
  intros zy yq gap j other.
  pose proof (compose zy yq) as both.
  pose proof (gap j other) as strict.
  change (z j + ((a + b) + ((a + b) + 0)) < z w) in strict.
  rewrite Nat.add_0_r, (Nat.add_assoc (z j) (a + b) (a + b)) in strict.
  assert (shifted : q j + (a + b) < q w + (a + b)).
  { refine (Nat.le_lt_trans _ (z j + (a + b) + (a + b)) _ _ _).
    - apply Nat.add_le_mono_r. exact (proj2 (both j)).
    - eapply Nat.lt_le_trans. exact strict. exact (proj1 (both w)). }
  rewrite <- Nat.add_lt_mono_r in shifted. exact shifted.
Qed.

(* false is token zero. The state is exact, but the changed table alone
   reverses the winner despite a strict margin for the state-only bound. *)
Theorem tableFlip :
  let z := fun i : bool => if i then 1 else 2 in
  let q := fun i : bool => if i then 2 else 1 in
  Within z z 0 /\ Within z q 1 /\ Wins z false /\ Margin z false 0 /\
  Wins q true /\ ~ Wins q false.
Proof.
  cbn zeta.
  split. { intros [|]; split; repeat constructor. }
  split. { intros [|]; split; repeat constructor. }
  split. { intros [|] ne. exact (Nat.lt_succ_diag_r 1). exact (False_rect _ (ne eq_refl)). }
  split. { intros [|] ne. exact (Nat.lt_succ_diag_r 1). exact (False_rect _ (ne eq_refl)). }
  split. { intros [|] ne. exact (False_rect _ (ne eq_refl)). exact (Nat.lt_succ_diag_r 1). }
  intro won. assert (ne : true <> false) by discriminate.
  exact (Nat.lt_irrefl 1 (Nat.lt_trans 1 2 1 (Nat.lt_succ_diag_r 1) (won true ne))).
Qed.

(* Equality at twice the total radius does not guarantee a unique winner. *)
Theorem equalityTie :
  let z := fun i : bool => if i then 0 else 2 in
  let q := fun _ : bool => 1 in
  Within z z 0 /\ Within z q 1 /\ Wins z false /\ Margin z false 0 /\
  z true + 2 * (0 + 1) = z false /\ q true = q false /\ forall i, ~ Wins q i.
Proof.
  cbn zeta.
  split. { intros [|]; split; repeat constructor. }
  split. { intros [|]; split; repeat constructor. }
  split. { intros [|] ne. exact (Nat.lt_0_succ 1). exact (False_rect _ (ne eq_refl)). }
  split. { intros [|] ne. exact (Nat.lt_0_succ 1). exact (False_rect _ (ne eq_refl)). }
  split. reflexivity. split. reflexivity.
  intros i won. assert (ne : negb i <> i) by (destruct i; discriminate).
  exact (Nat.lt_irrefl 1 (won (negb i) ne)).
Qed.

End TableGap.

Print Assumptions TableGap.compose.
Print Assumptions TableGap.preserve.
Print Assumptions TableGap.tableFlip.
Print Assumptions TableGap.equalityTie.
