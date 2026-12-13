(* Independent natural-number proof for fixed-denominator rank-16 removal.
   Common units per comparison. All input calibration facts are hypotheses. *)
From Coq Require Import PeanoNat.
Module Route16.

Theorem regroup a b c d : (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  rewrite (Nat.add_assoc (a+b) c d), (Nat.add_assoc (a+c) b d).
  rewrite <- (Nat.add_assoc a b c), (Nat.add_comm b c), (Nat.add_assoc a c b).
  reflexivity.
Qed.

Theorem addMul a b c : (a + b) * c = a * c + b * c.
Proof.
  induction c as [|c ih].
  - now rewrite !Nat.mul_0_r.
  - rewrite !Nat.mul_succ_r, ih. apply regroup.
Qed.

(* Worst coordinate after orienting the signed deleted term.
   Both sides of the equality include their own rounding residual. *)
Theorem deletionBound (D e s q B delta hi lo u v re rf : nat) :
  hi = lo + e ->
  D * hi + s * (q * v) + rf = D * lo + s * (q * u) + re ->
  u <= B -> re <= D * delta -> D * e <= s * (q * B) + D * delta.
Proof.
  intros dist balance amplitude residual.
  assert (bound : D * hi <= D * lo + (s * (q * B) + D * delta)).
  { eapply (Nat.le_trans _ (D * hi + s * (q * v) + rf) _).
    - eapply (Nat.le_trans _ (D * hi + s * (q * v)) _).
      apply Nat.le_add_r. apply Nat.le_add_r.
    - rewrite balance, Nat.add_assoc. apply Nat.add_le_mono.
      + apply Nat.add_le_mono. apply Nat.le_refl.
        apply Nat.mul_le_mono. apply Nat.le_refl.
        apply Nat.mul_le_mono. apply Nat.le_refl. exact amplitude.
      + exact residual. }
  rewrite dist, Nat.mul_add_distr_l in bound.
  rewrite <- Nat.add_le_mono_l in bound. exact bound.
Qed.

Theorem seedBound D e s q B delta seed :
  0 < D -> D * e <= s * (q * B) + D * delta ->
  s * (q * B) + D * delta <= D * seed -> e <= seed.
Proof.
  intros pos drop cap.
  assert (scaled : D * e <= D * seed). { eapply Nat.le_trans. exact drop. exact cap. }
  rewrite <- Nat.mul_le_mono_pos_l in scaled by exact pos. exact scaled.
Qed.

Theorem pair a b a' b' E :
  b + 2 * E < a -> a <= a' + E -> b' <= b + E -> b' < a'.
Proof.
  intros margin fall rise.
  replace (2 * E) with (E + E) in margin.
  2: { change (E + E = E + (E + 0)). now rewrite Nat.add_0_r. }
  rewrite Nat.add_assoc in margin.
  assert (shifted : b' + E < a' + E).
  { eapply (Nat.le_lt_trans _ (b + E + E) _).
    - apply Nat.add_le_mono. exact rise. apply Nat.le_refl.
    - eapply Nat.lt_le_trans. exact margin. exact fall. }
  rewrite <- Nat.add_lt_mono_r in shifted. exact shifted.
Qed.

Definition Moves n (x y : nat -> nat) E :=
  forall i, i < n -> x i <= y i + E /\ y i <= x i + E.

Definition Gap n (a : nat -> bool) (x : nat -> nat) E :=
  forall i j, i < n -> j < n -> a i = true -> a j = false -> x j + 2 * E < x i.

Definition Ahead n (a : nat -> bool) (y : nat -> nat) :=
  forall i j, i < n -> j < n -> a i = true -> a j = false -> y j < y i.

Definition WeakTop n (b : nat -> bool) (y : nat -> nat) :=
  forall i j, i < n -> j < n -> b i = true -> b j = false -> y j <= y i.

Theorem inflate n E F x y : Moves n x y E -> E <= F -> Moves n x y F.
Proof.
  intros m le i hi. destruct (m i hi) as [lo up]. split.
  - eapply Nat.le_trans. exact lo. apply Nat.add_le_mono. apply Nat.le_refl. exact le.
  - eapply Nat.le_trans. exact up. apply Nat.add_le_mono. apply Nat.le_refl. exact le.
Qed.

Theorem allPairs n E a x y : Gap n a x E -> Moves n x y E -> Ahead n a y.
Proof.
  intros margin moves i j hi hj ai aj.
  eapply pair. exact (margin i j hi hj ai aj).
  exact (proj1 (moves i hi)). exact (proj2 (moves j hj)).
Qed.

Definition bit (v : bool) := if v then 1 else 0.
Fixpoint size (a : nat -> bool) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => size a k + bit (a k)
  end.

(* Different maximizers may witness the two maximum k-subset sums. *)
Fixpoint subtotal (a : nat -> bool) (x : nat -> nat) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => subtotal a x k + bit (a k) * x k
  end.

Definition TopSum n k x u :=
  (exists a, size a n = k /\ subtotal a x n = u) /\
  (forall a, size a n = k -> subtotal a x n <= u).

Theorem subtotalBound (a : nat -> bool) (x y : nat -> nat) E n :
  (forall i, i < n -> x i <= y i + E) ->
  subtotal a x n <= subtotal a y n + size a n * E.
Proof.
  induction n as [|n ih]; intro m.
  - apply Nat.le_0_l.
  - change (subtotal a x n + bit (a n) * x n <=
      (subtotal a y n + bit (a n) * y n) + (size a n + bit (a n)) * E).
    rewrite addMul, regroup.
    apply Nat.add_le_mono.
    + apply ih. intros i hi. apply m. exact (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r n)).
    + rewrite <- Nat.mul_add_distr_l.
      apply Nat.mul_le_mono. apply Nat.le_refl. apply m. apply Nat.lt_succ_diag_r.
Qed.

Theorem maxDrift n k E u v x y :
  Moves n x y E -> TopSum n k x u -> TopSum n k y v ->
  u <= v + k * E /\ v <= u + k * E.
Proof.
  intros m [[a [ha ax]] upperX] [[b [hb bysum]] upperY]. split.
  - assert (bound := subtotalBound a x y E n (fun i hi => proj1 (m i hi))).
    rewrite ax, ha in bound. eapply Nat.le_trans. exact bound.
    apply Nat.add_le_mono. exact (upperY a ha). apply Nat.le_refl.
  - assert (bound := subtotalBound b y x E n (fun i hi => proj2 (m i hi))).
    rewrite bysum, hb in bound. eapply Nat.le_trans. exact bound.
    apply Nat.add_le_mono. exact (upperX b hb). apply Nat.le_refl.
Qed.

Definition Same n (a b : nat -> bool) :=
  forall i, i < n -> a i = b i.

Definition NoCross n (a b : nat -> bool) :=
  forall i j, i < n -> j < n -> a i = true -> b i = false ->
    a j = false -> b j = true -> False.

Theorem bitMono a b : (a = true -> b = true) -> bit a <= bit b.
Proof.
  intro h. destruct a.
  - rewrite (h eq_refl). apply Nat.le_refl.
  - apply Nat.le_0_l.
Qed.

Theorem sizeMono (a b : nat -> bool) n :
  (forall i, i < n -> a i = true -> b i = true) -> size a n <= size b n.
Proof.
  induction n as [|n ih]; intro h.
  - exact (Nat.le_refl 0).
  - change (size a n + bit (a n) <= size b n + bit (b n)).
    apply Nat.add_le_mono.
    + apply ih. intros i hi. apply h. exact (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r n)).
    + apply bitMono. apply h. apply Nat.lt_succ_diag_r.
Qed.

Theorem noLastLoss n a b :
  size a (S n) = size b (S n) -> NoCross (S n) a b ->
  a n = true -> b n = false -> False.
Proof.
  intros equal ex ha hb.
  assert (sub : size b n <= size a n).
  { apply sizeMono. intros j hj bj. destruct (a j) eqn:aj.
    - reflexivity.
    - exfalso. exact (ex n j (Nat.lt_succ_diag_r n)
        (Nat.lt_trans _ _ _ hj (Nat.lt_succ_diag_r n)) ha hb aj bj). }
  change (size a n + bit (a n) = size b n + bit (b n)) in equal.
  rewrite ha, hb in equal. cbn [bit] in equal.
  rewrite Nat.add_0_r, Nat.add_1_r in equal. rewrite <- equal in sub.
  exact (Nat.lt_irrefl _ sub).
Qed.

Theorem equalMask n a b : size a n = size b n -> NoCross n a b -> Same n a b.
Proof.
  induction n as [|n ih]; intros equal ex.
  - intros i hi. inversion hi.
  - assert (rev : NoCross (S n) b a).
    { intros i j hi hj bi ai bj aj. exact (ex j i hj hi aj bj ai bi). }
    assert (last : a n = b n).
    { destruct (a n) eqn:ha; destruct (b n) eqn:hb.
      - reflexivity.
      - exfalso. exact (noLastLoss n a b equal ex ha hb).
      - exfalso. exact (noLastLoss n b a (eq_sym equal) rev hb ha).
      - reflexivity. }
    change (size a n + bit (a n) = size b n + bit (b n)) in equal.
    rewrite last, Nat.add_cancel_r in equal.
    assert (sub : NoCross n a b).
    { intros i j hi hj. exact (ex i j (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r n))
        (Nat.lt_trans _ _ _ hj (Nat.lt_succ_diag_r n))). }
    intros i hi.
    destruct (proj1 (Nat.lt_eq_cases i n) (le_S_n _ _ hi)) as [lt|eq].
    + exact (ih equal sub i lt).
    + rewrite eq. exact last.
Qed.

Theorem selected n E a b x y :
  size a n = size b n -> WeakTop n b y ->
  Gap n a x E -> Moves n x y E -> Same n a b.
Proof.
  intros equal weak margin moves. apply equalMask. exact equal.
  intros i j hi hj ai bi aj bj.
  apply (Nat.lt_irrefl (y j)).
  eapply Nat.lt_le_trans. exact (allPairs n E a x y margin moves i j hi hj ai aj).
  exact (weak j i hj hi bj bi).
Qed.

Theorem slotStable n a b c d : Same n a b -> Same n c d ->
  forall i, i < n -> (a i = true /\ c i = false <-> b i = true /\ d i = false).
Proof.
  intros outer inner i hi. rewrite (outer i hi), (inner i hi). split; intro h; exact h.
Qed.

Record Stage := mkStage {
  width : nat;
  base : nat -> nat;
  changed : nat -> nat;
  oldMask : nat -> bool;
  newMask : nat -> bool;
  gain : nat;
  rounding : nat
}.

Definition err d r := gain d * r + rounding d.
Definition Valid d e :=
  size (oldMask d) (width d) = size (newMask d) (width d) /\
  WeakTop (width d) (newMask d) (changed d) /\
  Moves (width d) (base d) (changed d) (err d e).
Definition Guard d r := Gap (width d) (oldMask d) (base d) (err d r).
Definition Fixed d := Same (width d) (oldMask d) (newMask d).

Theorem movesBound d e r : e <= r ->
  Moves (width d) (base d) (changed d) (err d e) ->
  Moves (width d) (base d) (changed d) (err d r).
Proof.
  intros le moves. eapply inflate. exact moves. unfold err.
  apply Nat.add_le_mono. apply Nat.mul_le_mono. apply Nat.le_refl. exact le.
  apply Nat.le_refl.
Qed.

Theorem stageFixed d e r : e <= r -> Valid d e -> Guard d r -> Fixed d.
Proof.
  intros bound [equal [weak moves]] guard.
  exact (selected _ _ _ _ _ _ equal weak guard (movesBound d e r bound moves)).
Qed.

Record Trace := mkTrace {
  error : nat -> nat;
  seed : nat;
  L : nat -> nat;
  tau : nat -> nat;
  route : nat -> Stage
}.

Fixpoint radius (p : Trace) (t : nat) : nat :=
  match t with
  | 0 => seed p
  | S k => L p k * radius p k + tau p k
  end.

(* Selection agreement is only a premise for the transition to the
   NEXT state. It is not a premise for the current score deviations. *)
Record Conditions (p : Trace) (T : nat) : Prop := mkConditions {
  valid : forall t, t < T -> Valid (route p t) (error p t);
  guard : forall t, t < T -> Guard (route p t) (radius p t);
  update : forall t, t < T -> Fixed (route p t) ->
    error p (S t) <= L p t * error p t + tau p t
}.

Theorem prefixBound p T : error p 0 <= seed p -> Conditions p T ->
  forall t, t <= T -> error p t <= radius p t.
Proof.
  intros initial [hv hg hu] t. induction t as [|t ih]; intro ht.
  - exact initial.
  - assert (bound : error p t <= radius p t).
    { apply ih. exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r t) ht). }
    assert (same : Fixed (route p t)).
    { exact (stageFixed _ _ _ bound (hv t ht) (hg t ht)). }
    eapply Nat.le_trans. exact (hu t ht same).
    cbn [radius]. apply Nat.add_le_mono.
    + apply Nat.mul_le_mono. apply Nat.le_refl. exact bound.
    + apply Nat.le_refl.
Qed.

Theorem allRoutes p T : error p 0 <= seed p -> Conditions p T ->
  forall t, t < T -> Fixed (route p t).
Proof.
  intros initial h t ht.
  assert (bound := prefixBound p T initial h t (Nat.lt_le_incl _ _ ht)).
  destruct h as [hv hg hu]. exact (stageFixed _ _ _ bound (hv t ht) (hg t ht)).
Qed.

Theorem throughOutput p T out D s q B delta :
  0 < D ->
  D * error p 0 <= s * (q * B) + D * delta ->
  s * (q * B) + D * delta <= D * seed p ->
  Conditions p T -> Valid out (error p T) -> Guard out (radius p T) ->
  (forall t, t <= T -> error p t <= radius p t) /\
  (forall t, t < T -> Fixed (route p t)) /\ Fixed out.
Proof.
  intros pos drop cap h v g.
  assert (initial := seedBound _ _ _ _ _ _ _ pos drop cap).
  assert (bound := prefixBound p T initial h).
  split. exact bound. split. exact (allRoutes p T initial h).
  exact (stageFixed _ _ _ (bound T (Nat.le_refl _)) v g).
Qed.

Theorem finalOrder p T d :
  error p 0 <= seed p -> Conditions p T ->
  Moves (width d) (base d) (changed d) (err d (error p T)) ->
  (forall i j, i < width d -> j < width d -> base d j < base d i ->
    base d j + 2 * err d (radius p T) < base d i) ->
  forall i j, i < width d -> j < width d -> base d j < base d i ->
    changed d j < changed d i.
Proof.
  intros initial h m gaps i j hi hj lt.
  assert (bound := prefixBound p T initial h T (Nat.le_refl _)).
  assert (moves := movesBound d _ _ bound m).
  exact (pair _ _ _ _ _ (gaps i j hi hj lt) (proj1 (moves i hi)) (proj2 (moves j hj))).
Qed.

Theorem greedyToken p T d i j :
  error p 0 <= seed p -> Conditions p T ->
  Moves (width d) (base d) (changed d) (err d (error p T)) ->
  i < width d -> j < width d ->
  (forall k, k < width d -> k <> i ->
    base d k + 2 * err d (radius p T) < base d i) ->
  (forall k, k < width d -> changed d k <= changed d j) -> j = i.
Proof.
  intros initial h m hi hj best picked.
  assert (bound := prefixBound p T initial h T (Nat.le_refl _)).
  assert (moves := movesBound d _ _ bound m).
  destruct (Nat.eq_dec j i) as [eq|neq]. exact eq.
  exfalso. apply (Nat.lt_irrefl (changed d j)).
  eapply Nat.lt_le_trans.
  - exact (pair _ _ _ _ _ (best j hj neq) (proj1 (moves i hi)) (proj2 (moves j hj))).
  - exact (picked i hi).
Qed.

Theorem equalityTie :
  0 + 2 * 1 = 2 /\ 2 <= 1 + 1 /\ 1 <= 0 + 1 /\ ~ (1 < 1).
Proof.
  split. reflexivity. split. exact (Nat.le_refl 2). split. exact (Nat.le_refl 1).
  exact (Nat.lt_irrefl 1).
Qed.

Theorem staleRadiusFlip :
  2 + 2 * 1 < 8 /\ 4 * 1 + 0 = 4 /\ 8 <= 4 + 4 /\ 6 <= 2 + 4 /\
  4 < 6 /\ ~ (2 + 2 * 4 < 8).
Proof.
  split. repeat constructor. split. reflexivity. split. exact (Nat.le_refl 8).
  split. exact (Nat.le_refl 6). split. repeat constructor.
  intro bad. apply (Nat.lt_irrefl 10).
  eapply Nat.lt_le_trans. exact bad. repeat constructor.
Qed.

(* A single common offset shifts the signed coordinate interval to [0,w]. *)
Theorem uniformGap g q w :
    (forall x y, x <= w -> y <= w -> y * q < g + x * q) <-> w * q < g.
Proof.
  split.
  - intro h. specialize (h 0 w (Nat.le_0_l _) (Nat.le_refl _)).
    rewrite Nat.mul_0_l, Nat.add_0_r in h. exact h.
  - intros h x y _ hy.
    eapply (Nat.le_lt_trans _ (w * q)).
    + apply Nat.mul_le_mono. exact hy. apply Nat.le_refl.
    + eapply Nat.lt_le_trans. exact h. apply Nat.le_add_r.
Qed.

Definition first16 (i : nat) := Nat.ltb i 16.
Definition firstScores (m i : nat) := if first16 i then 2 * m + 1 else 0.
Definition topTwo (left right : nat) := if Nat.ltb left right then 1 else 0.

(* Deleting the last term changes the second-stage argmax despite any
   desired first-stage cut margin. Both second-stage orders are strict. *)
Theorem downstreamFlip m D e :
    0 < D -> 0 < e ->
    size first16 17 = 16 /\ Gap 17 first16 (firstScores m) m /\
    D * e < D * (e + e) /\ 0 < D * e /\
    topTwo (D * (e + e)) (D * e) = 0 /\ topTwo 0 (D * e) = 1.
Proof.
  intros hd he.
  assert (hot : D * e < D * (e + e)).
  { apply Nat.mul_lt_mono_pos_l. exact hd. apply Nat.lt_add_pos_r. exact he. }
  assert (cold : 0 < D * e).
  { apply Nat.mul_pos_pos. exact hd. exact he. }
  split. reflexivity. split.
  - intros i j _ _ ai aj. unfold firstScores. rewrite ai, aj, Nat.add_0_l, Nat.add_1_r.
    apply Nat.lt_succ_diag_r.
  - split. exact hot. split. exact cold. split.
    + unfold topTwo. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.lt_le_incl _ _ hot)). reflexivity.
    + unfold topTwo. rewrite (proj2 (Nat.ltb_lt _ _) cold). reflexivity.
Qed.

Definition dispatch s := match s with 0 => 15 | S i => i end.
Definition leftTerm r := match r with 0 => 1 | 14 => 5 | _ => 0 end.
Definition rightTerm r := match r with 15 => 2 | _ => 0 end.
Definition afterMute slot (term : nat -> nat) :=
  subtotal (fun i => negb (Nat.eqb i slot)) (fun i => term (dispatch i)) 16.

Theorem dispatchFlip :
    dispatch 0 = 15 /\ dispatch 15 = 14 /\
    afterMute 0 leftTerm = 6 /\ afterMute 0 rightTerm = 0 /\
    afterMute 15 leftTerm = 1 /\ afterMute 15 rightTerm = 2 /\
    topTwo (afterMute 0 leftTerm) (afterMute 0 rightTerm) = 0 /\
    topTwo (afterMute 15 leftTerm) (afterMute 15 rightTerm) = 1.
Proof.
  repeat split.
Qed.

End Route16.

Print Assumptions Route16.regroup.
Print Assumptions Route16.addMul.
Print Assumptions Route16.deletionBound.
Print Assumptions Route16.seedBound.
Print Assumptions Route16.pair.
Print Assumptions Route16.inflate.
Print Assumptions Route16.allPairs.
Print Assumptions Route16.subtotalBound.
Print Assumptions Route16.maxDrift.
Print Assumptions Route16.bitMono.
Print Assumptions Route16.sizeMono.
Print Assumptions Route16.noLastLoss.
Print Assumptions Route16.equalMask.
Print Assumptions Route16.selected.
Print Assumptions Route16.slotStable.
Print Assumptions Route16.movesBound.
Print Assumptions Route16.stageFixed.
Print Assumptions Route16.prefixBound.
Print Assumptions Route16.allRoutes.
Print Assumptions Route16.throughOutput.
Print Assumptions Route16.finalOrder.
Print Assumptions Route16.greedyToken.
Print Assumptions Route16.equalityTie.
Print Assumptions Route16.staleRadiusFlip.
Print Assumptions Route16.uniformGap.
Print Assumptions Route16.downstreamFlip.
Print Assumptions Route16.dispatchFlip.
