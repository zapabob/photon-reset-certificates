(* Deterministic speculative decoding. Histories are newest first. Drafts
   and published tokens are in chronological order. A predictor has access
   to the committed history alone, never a rejected suffix. This is a
   semantic hypothesis about the verifier, not a check of a device cache. *)
From Coq Require Import List PeanoNat.
Import ListNotations.
Module SpeculativePrefix.

Definition History := list nat.
Definition Predictor := History -> nat.

Fixpoint consume (h : History) (xs : list nat) : History :=
  match xs with
  | [] => h
  | x :: tail => consume (x :: h) tail
  end.

Fixpoint greedy (r : Predictor) (h : History) (n : nat) : list nat :=
  match n with
  | 0 => []
  | S m => r h :: greedy r (r h :: h) m
  end.

(* The terminal prediction is the correction or the all-match bonus.
   It can be withheld by publishing only a prefix of this window. *)
Fixpoint window (v : Predictor) (h : History) (ds : list nat) : list nat :=
  match ds with
  | [] => [v h]
  | d :: tail =>
      if Nat.eqb d (v h) then d :: window v (d :: h) tail else [v h]
  end.

Definition Prefix (out xs : list nat) : Prop :=
  exists tail, xs = out ++ tail.

Fixpoint publish (stop : nat -> bool) (fuel : nat) (xs : list nat) : list nat :=
  match fuel, xs with
  | S m, x :: tail => x :: (if stop x then [] else publish stop m tail)
  | _, _ => []
  end.

Fixpoint Matches (v : Predictor) (h : History) (pre : list nat) : Prop :=
  match pre with
  | [] => True
  | d :: tail => d = v h /\ Matches v (d :: h) tail
  end.

Definition Boundary (v : Predictor) (h : History) (rest : list nat) : Prop :=
  match rest with
  | [] => True
  | d :: _ => d <> v h
  end.

(* Only decisions used along the reference prefix require agreement. *)
Fixpoint Agrees (r v : Predictor) (h : History) (n : nat) : Prop :=
  match n with
  | 0 => True
  | S m => v h = r h /\ Agrees r v (r h :: h) m
  end.

Theorem mismatch (v : Predictor) h d ds :
  d <> v h -> window v h (d :: ds) = [v h].
Proof. intro neq. apply Nat.eqb_neq in neq. cbn. now rewrite neq. Qed.

Theorem accepted (v : Predictor) h d ds :
  d = v h -> window v h (d :: ds) = d :: window v (d :: h) ds.
Proof. intro eq. apply Nat.eqb_eq in eq. cbn. now rewrite eq. Qed.

Theorem splitDraft v h ds :
  exists pre rest, ds = pre ++ rest /\ Matches v h pre /\
                   Boundary v (consume h pre) rest.
Proof.
  revert h. induction ds as [|d ds ih]; intro h.
  - exists [], []. repeat split.
  - destruct (Nat.eqb d (v h)) eqn:e.
    + apply Nat.eqb_eq in e.
      destruct (ih (d :: h)) as [pre [rest [split [matched bound]]]].
      exists (d :: pre), rest. cbn. rewrite split. repeat split; assumption.
    + apply Nat.eqb_neq in e. exists [], (d :: ds). repeat split. exact e.
Qed.

Theorem matchedTail v h pre rest :
  Matches v h pre ->
  window v h (pre ++ rest) = pre ++ window v (consume h pre) rest.
Proof.
  revert h. induction pre as [|d pre ih]; intros h matched.
  - reflexivity.
  - destruct matched as [e m]. cbn. apply Nat.eqb_eq in e.
    rewrite e. f_equal. exact (ih (d :: h) m).
Qed.

Theorem correctionAt v h pre bad rest :
  Matches v h pre -> bad <> v (consume h pre) ->
  window v h (pre ++ bad :: rest) = pre ++ [v (consume h pre)].
Proof.
  intros m b. rewrite (matchedTail v h pre _ m).
  cbn. apply Nat.eqb_neq in b. now rewrite b.
Qed.

Theorem bonusAt v h pre :
  Matches v h pre -> window v h pre = pre ++ [v (consume h pre)].
Proof.
  intro m. pose proof (matchedTail v h pre [] m) as t.
  rewrite app_nil_r in t. exact t.
Qed.

Theorem atBoundary v h pre rest :
  Matches v h pre -> Boundary v (consume h pre) rest ->
  window v h (pre ++ rest) = pre ++ [v (consume h pre)].
Proof.
  intros m b. destruct rest as [|bad rest].
  - rewrite app_nil_r. exact (bonusAt v h pre m).
  - apply correctionAt; assumption.
Qed.

Theorem consumeLast h xs x :
  consume h (xs ++ [x]) = x :: consume h xs.
Proof.
  revert h. induction xs as [|y xs ih]; intro h.
  - reflexivity.
  - exact (ih (y :: h)).
Qed.

Theorem consumeLength h xs :
  length (consume h xs) = length h + length xs.
Proof.
  revert h. induction xs as [|x xs ih]; intro h.
  - cbn. now rewrite Nat.add_0_r.
  - cbn. rewrite ih. cbn. now rewrite Nat.add_succ_r.
Qed.

Theorem lengthLast (pre : list nat) x :
  length (pre ++ [x]) = length pre + 1.
Proof.
  induction pre as [|d pre ih].
  - reflexivity.
  - cbn. now rewrite ih.
Qed.

(* Before verification h has length L = S b, with its last token pending
   and b cached rows. For the untruncated window accepting r draft tokens
   leaves one new prediction pending. Its cache length is b + (r+1) = L+r.
   This counts logical rows. It makes no assertion about physical writes. *)
Theorem pending v x cache pre rest :
  Matches v (x :: cache) pre -> Boundary v (consume (x :: cache) pre) rest ->
  let state := consume (x :: cache) pre in
  let tokens := window v (x :: cache) (pre ++ rest) in
  tokens = pre ++ [v state] /\
  length tokens = length pre + 1 /\
  consume (x :: cache) tokens = v state :: state /\
  length state = length cache + (length pre + 1) /\
  length cache + (length pre + 1) = length (x :: cache) + length pre.
Proof.
  intros m b. cbn zeta. rewrite (atBoundary _ _ _ _ m b).
  rewrite lengthLast, consumeLast, consumeLength. cbn.
  rewrite Nat.add_1_r, Nat.add_succ_r. repeat split.
Qed.

Fixpoint afterRows (r : Predictor) (h : History) (n : nat) : History :=
  match n with
  | 0 => h
  | S i => afterRows r (r h :: h) i
  end.

Theorem rowAgreement (r v : Predictor) h n :
  (forall i, i < n -> v (afterRows r h i) = r (afterRows r h i)) ->
  Agrees r v h n.
Proof.
  revert h. induction n as [|n ih]; intros h rows.
  - exact I.
  - split.
    + exact (rows 0 (Nat.lt_0_succ n)).
    + apply ih. intros i lt. exact (rows (S i) (proj1 (Nat.succ_lt_mono _ _) lt)).
Qed.

Theorem agreementIff r v h n :
  Agrees r v h n <-> greedy v h n = greedy r h n.
Proof.
  revert h. induction n as [|n ih]; intro h.
  - split. intros _. reflexivity. intros _. exact I.
  - cbn. split.
    + intros [hd tl]. rewrite hd. f_equal. apply (proj1 (ih _)). exact tl.
    + intro e. injection e as hd tl. split. exact hd.
      rewrite hd in tl. exact (proj2 (ih _) tl).
Qed.

Theorem windowGreedy v h ds :
  window v h ds = greedy v h (length (window v h ds)).
Proof.
  revert h. induction ds as [|d ds ih]; intro h.
  - reflexivity.
  - destruct (Nat.eqb d (v h)) eqn:e.
    + apply Nat.eqb_eq in e. rewrite (accepted v h d ds e).
      subst d. cbn. f_equal. apply ih.
    + apply Nat.eqb_neq in e. rewrite (mismatch v h d ds e). reflexivity.
Qed.

Theorem greedyPrefix v h out xs :
  Prefix out xs -> xs = greedy v h (length xs) ->
  out = greedy v h (length out).
Proof.
  intros [tail e]. subst xs. revert h.
  induction out as [|x out ih]; intros h eq.
  - reflexivity.
  - cbn in eq |- *. injection eq as hd more.
    rewrite hd. f_equal. exact (ih _ more).
Qed.

Theorem certifiedPrefix r v h ds out :
  Prefix out (window v h ds) ->
  (Agrees r v h (length out) <-> out = greedy r h (length out)).
Proof.
  intro p. pose proof (greedyPrefix v h out _ p (windowGreedy v h ds)) as e.
  rewrite agreementIff. split.
  - intro same. exact (eq_trans e same).
  - intro same. exact (eq_trans (eq_sym e) same).
Qed.

Theorem publishedPrefix stop fuel xs : Prefix (publish stop fuel xs) xs.
Proof.
  revert xs. induction fuel as [|n ih]; intros xs.
  - exists xs. reflexivity.
  - destruct xs as [|x xs].
    + exists []. reflexivity.
    + cbn. destruct (stop x).
      * exists xs. reflexivity.
      * destruct (ih xs) as [tail e]. exists tail. cbn. now f_equal.
Qed.

Definition emit (v : Predictor) h ds stop cap :=
  publish stop cap (window v h ds).

Theorem certifiedEmission r v h ds stop cap :
  Agrees r v h (length (emit v h ds stop cap)) <->
  emit v h ds stop cap = greedy r h (length (emit v h ds stop cap)).
Proof.
  exact (certifiedPrefix r v h ds _ (publishedPrefix stop cap _)).
Qed.

(* The lower bound on the same eligible family is an input. The statement
   does not minimize latency or compare schedules with different coverage. *)
Theorem scheduleTransfer {Plan : Type} (eligible : Plan -> Prop) (cost : Plan -> nat)
    (verify : Plan -> Predictor) (draft : Plan -> list nat) (r : Predictor)
    (h : History) (stop : nat -> bool) (cap bound : nat) (chosen : Plan) :
  eligible chosen -> cost chosen <= bound ->
  (forall b, eligible b -> bound <= cost b) ->
  (forall b, eligible b -> forall i, i < length (emit (verify b) h (draft b) stop cap) ->
      verify b (afterRows r h i) = r (afterRows r h i)) ->
  let tokens := emit (verify chosen) h (draft chosen) stop cap in
  tokens = greedy r h (length tokens) /\ cost chosen = bound /\
    forall b, eligible b -> cost chosen <= cost b.
Proof.
  intros pick budget lower rows. cbn zeta. split.
  - apply (proj1 (certifiedEmission r (verify chosen) h (draft chosen) stop cap)).
    apply rowAgreement. exact (rows chosen pick).
  - split.
    + exact (Nat.le_antisymm _ _ budget (lower chosen pick)).
    + intros b ok. exact (Nat.le_trans _ _ _ budget (lower b ok)).
Qed.

Definition Causal (row : History -> list nat -> nat) : Prop :=
  forall h future other, row h future = row h other.

Definition liftRow (v : Predictor) (h : History) (_future : list nat) := v h.

Theorem ignoresFuture v : Causal (liftRow v).
Proof. intros h future other. reflexivity. Qed.

(* A matched first draft gives no guarantee for the next published
   prediction, whether that prediction corrects a mismatch or is a bonus. *)
Theorem causalCounterexample :
  let ref : Predictor := fun _ => 0 in
  let bad : Predictor := fun h => length h in
  Causal (liftRow ref) /\ Causal (liftRow bad) /\ Agrees ref bad [] 1 /\
  window bad [] [0] = [0; 1] /\ window bad [] [0; 2] = [0; 1] /\
  window bad [] [0] <> greedy ref [] 2 /\
  window bad [] [0; 2] <> greedy ref [] 2.
Proof.
  cbn zeta. split. apply ignoresFuture. split. apply ignoresFuture.
  repeat split; discriminate.
Qed.

End SpeculativePrefix.

Print Assumptions SpeculativePrefix.mismatch.
Print Assumptions SpeculativePrefix.accepted.
Print Assumptions SpeculativePrefix.splitDraft.
Print Assumptions SpeculativePrefix.matchedTail.
Print Assumptions SpeculativePrefix.correctionAt.
Print Assumptions SpeculativePrefix.bonusAt.
Print Assumptions SpeculativePrefix.atBoundary.
Print Assumptions SpeculativePrefix.consumeLast.
Print Assumptions SpeculativePrefix.consumeLength.
Print Assumptions SpeculativePrefix.lengthLast.
Print Assumptions SpeculativePrefix.pending.
Print Assumptions SpeculativePrefix.rowAgreement.
Print Assumptions SpeculativePrefix.agreementIff.
Print Assumptions SpeculativePrefix.windowGreedy.
Print Assumptions SpeculativePrefix.greedyPrefix.
Print Assumptions SpeculativePrefix.certifiedPrefix.
Print Assumptions SpeculativePrefix.publishedPrefix.
Print Assumptions SpeculativePrefix.certifiedEmission.
Print Assumptions SpeculativePrefix.scheduleTransfer.
Print Assumptions SpeculativePrefix.ignoresFuture.
Print Assumptions SpeculativePrefix.causalCounterexample.
