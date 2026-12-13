(* One serialized QSA stream. The type A represents one complete encoded
   cell of both arrays including every head and every scale. All addresses
   and payloads use mathematical integers. Overflow and ordering of GPU
   writes and reads are separate implementation obligations. *)
From Coq Require Import List PeanoNat NArith.
Import ListNotations.
Module KVResidency.

Definition address := (nat * nat)%type.
Section Cells.
Variable A : Type.
Record cache := { host : nat -> nat -> A; slot : nat -> nat -> A;
                  table : nat -> option nat }.
Variables P S : nat.

Record good (c : cache) : Prop := {
  bounds : forall p s, table c p = Some s -> p < P /\ s < S;
  unique : forall p q s, table c p = Some s -> table c q = Some s -> p = q;
  fresh : forall p s, table c p = Some s -> forall i, i < 4 -> slot c s i = host c p i
}.

Theorem empty (h g : nat -> nat -> A) :
  good {|host := h; slot := g; table := fun _ => None|}.
Proof. constructor; intros; discriminate. Qed.

Definition eqslot (x y : option nat) : {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Definition write_cell c p i x :=
  {| host := fun q j => if Nat.eq_dec q p then
       if Nat.eq_dec j i then x else host c q j else host c q j;
     slot := fun t j => if eqslot (table c p) (Some t) then
       if Nat.eq_dec j i then x else slot c t j else slot c t j;
     table := table c |}.

Theorem hit_write c p i s x : table c p = Some s ->
  host (write_cell c p i x) p i = x /\ slot (write_cell c p i x) s i = x.
Proof.
  intros h. cbn [write_cell host slot].
  destruct (Nat.eq_dec p p), (Nat.eq_dec i i), (eqslot (table c p) (Some s));
    split; congruence.
Qed.

Theorem miss_write c p i x : table c p = None ->
  host (write_cell c p i x) p i = x /\
  forall s j, slot (write_cell c p i x) s j = slot c s j.
Proof.
  intros h. cbn [write_cell host slot]. split.
  - destruct (Nat.eq_dec p p), (Nat.eq_dec i i); congruence.
  - intros s j. destruct (eqslot (table c p) (Some s)); congruence.
Qed.

Theorem write_other c p i q j t x : good c -> table c q = Some t ->
  q <> p \/ j <> i -> host (write_cell c p i x) q j = host c q j /\
  slot (write_cell c p i x) t j = slot c t j.
Proof.
  intros g h ne. cbn [write_cell host slot].
  destruct (Nat.eq_dec j i) as [eq|diff].
  - destruct ne as [other|n]; [|contradiction].
    destruct (Nat.eq_dec q p) as [same|]; [contradiction|].
    destruct (eqslot (table c p) (Some t)) as [alias|].
    + exfalso. apply other. exact (unique _ g _ _ _ h alias).
    + split; reflexivity.
  - destruct (Nat.eq_dec q p), (eqslot (table c p) (Some t)); split; reflexivity.
Qed.

Theorem write_good c p i x : good c -> good (write_cell c p i x).
Proof.
  intros g. constructor.
  - exact (bounds _ g).
  - exact (unique _ g).
  - intros q t h j hj. change (table c q = Some t) in h.
    destruct (Nat.eq_dec q p) as [same|np], (Nat.eq_dec j i) as [eq|ni].
    + subst. destruct (hit_write c p i t x h) as [hx sx]. now rewrite sx, hx.
    + destruct (write_other c p i q j t x g h (or_intror ni)) as [hh ss].
      rewrite ss, hh. exact (fresh _ g _ _ h _ hj).
    + destruct (write_other c p i q j t x g h (or_introl np)) as [hh ss].
      rewrite ss, hh. exact (fresh _ g _ _ h _ hj).
    + destruct (write_other c p i q j t x g h (or_introl np)) as [hh ss].
      rewrite ss, hh. exact (fresh _ g _ _ h _ hj).
Qed.

(* Invalidate the previous mapping and copy a whole page into the victim
   slot. Only the completed transfer is observable to downstream readers. *)
Definition install c p s :=
  {| host := host c;
     slot := fun t => if Nat.eq_dec t s then host c p else slot c t;
     table := fun q => if Nat.eq_dec q p then Some s
         else if eqslot (table c q) (Some s) then None else table c q |}.

Theorem placed c p s : table (install c p s) p = Some s /\
  forall i, slot (install c p s) s i = host c p i.
Proof.
  cbn [install table slot]. split.
  - destruct (Nat.eq_dec p p); congruence.
  - intros i. destruct (Nat.eq_dec s s); congruence.
Qed.

Theorem victim_removed c p s q : q <> p -> table c q = Some s ->
  table (install c p s) q = None.
Proof.
  intros ne h. cbn [install table].
  destruct (Nat.eq_dec q p), (eqslot (table c q) (Some s)); congruence.
Qed.

Theorem other_kept c p s q t : q <> p -> t <> s -> table c q = Some t ->
  table (install c p s) q = Some t /\ slot (install c p s) t = slot c t.
Proof.
  intros ne diff h. cbn [install table slot]. split.
  - destruct (Nat.eq_dec q p), (eqslot (table c q) (Some s)); congruence.
  - destruct (Nat.eq_dec t s); congruence.
Qed.

Theorem classify c p s q t : table (install c p s) q = Some t ->
  (q = p /\ t = s) \/ (t <> s /\ table c q = Some t).
Proof.
  cbn [install table]. destruct (Nat.eq_dec q p) as [eq|ne].
  - intro h. left. split; congruence.
  - destruct (eqslot (table c q) (Some s)) as [eq|diff].
    + discriminate.
    + intro h. right. split; congruence.
Qed.

Theorem install_good c p s : good c -> p < P -> s < S -> good (install c p s).
Proof.
  intros g hp hs. constructor.
  - intros q t h. destruct (classify _ _ _ _ _ h) as [[eq same]|[ne old]].
    + subst. exact (conj hp hs).
    + exact (bounds _ g _ _ old).
  - intros x y t hx hy.
    destruct (classify _ _ _ _ _ hx) as [[ax ex]|[nx ox]],
             (classify _ _ _ _ _ hy) as [[ay ey]|[ny oy]]; try congruence.
    exact (unique _ g _ _ _ ox oy).
  - intros q t h i hi. destruct (classify _ _ _ _ _ h) as [[eq same]|[ne old]].
    + subst. exact (proj2 (placed c p s) i).
    + cbn [install slot host]. destruct (Nat.eq_dec t s); [contradiction|].
      exact (fresh _ g _ _ old _ hi).
Qed.

(* Tail-first resolution. A miss may not evict a slot protected by the
   already resolved suffix. There is no transition on overflow. *)
Inductive resolve (start : cache) : list address -> cache -> Prop :=
| nil_case : resolve start [] start
| hit : forall xs u p i s, resolve start xs u -> i < 4 -> table u p = Some s ->
    resolve start ((p,i)::xs) u
| miss : forall xs u p i s, resolve start xs u -> i < 4 -> p < P -> s < S ->
    table u p = None -> (forall a, In a xs -> table u (fst a) <> Some s) ->
    resolve start ((p,i)::xs) (install u p s).

Definition ready (c : cache) (xs : list address) :=
  forall a, In a xs -> snd a < 4 /\ exists s, table c (fst a) = Some s.

Theorem resolved c xs u : good c -> resolve c xs u ->
  good u /\ ready u xs /\ host u = host c.
Proof.
  intros g r. induction r as [|ys b p i s rel [gb [ok same]] hi h
                             |ys b p i s rel [gb [ok same]] hi hp hs absent protect].
  - split. exact g. split. intros a nope. inversion nope. reflexivity.
  - split. exact gb. split; [|exact same]. intros a [eq|mem].
    + subst. split. exact hi. now exists s.
    + exact (ok a mem).
  - split. exact (install_good _ _ _ gb hp hs). split; [|exact same].
    intros a [eq|mem].
    + subst. split. exact hi. exists s. exact (proj1 (placed _ _ _)).
    + destruct (ok a mem) as [offset [t ht]]. split. exact offset. exists t.
      assert (ne : fst a <> p) by congruence.
      assert (diff : t <> s) by (pose proof (protect a mem); congruence).
      exact (proj1 (other_kept _ _ _ _ _ ne diff ht)).
Qed.

Fixpoint gather c (xs : list address) : option (list A) :=
  match xs with
  | [] => Some []
  | a :: ys =>
    match table c (fst a), gather c ys with
    | Some s, Some rest => Some (slot c s (snd a) :: rest)
    | _, _ => None
    end
  end.

Definition reference c (xs : list address) :=
  map (fun a => host c (fst a) (snd a)) xs.

Theorem gathered c xs : good c -> ready c xs -> gather c xs = Some (reference c xs).
Proof.
  intros g. induction xs as [|a ys ih].
  - reflexivity.
  - intros ok. destruct (ok a (or_introl eq_refl)) as [hi [s h]].
    specialize (ih (fun b hb => ok b (or_intror hb))).
    cbn [gather]. rewrite h, ih, (fresh _ g _ _ h _ hi). reflexivity.
Qed.

Inductive trace (start : cache) : cache -> Prop :=
| init : trace start start
| append : forall u p i x, trace start u -> p < P -> i < 4 ->
    trace start (write_cell u p i x)
| batch : forall u v xs, trace start u -> resolve u xs v -> trace start v.

Theorem trace_good c u : good c -> trace c u -> good u.
Proof.
  intros g tr. induction tr as [|u p i x _ ih hp hi |u v xs _ ih r].
  - exact g.
  - exact (write_good _ _ _ _ ih).
  - exact (proj1 (resolved _ _ _ ih r)).
Qed.

Theorem same_output {B D E : Type} c u v xs (attention : list A -> B)
    (downstream : D -> B -> E) (z : D) :
  good c -> trace c u -> resolve u xs v ->
  option_map (fun ys => downstream z (attention ys)) (gather v xs) =
    Some (downstream z (attention (reference u xs))).
Proof.
  intros g tr r. destruct (resolved _ _ _ (trace_good _ _ g tr) r) as [gv [ok same]].
  rewrite (gathered _ _ gv ok). unfold reference. rewrite same. reflexivity.
Qed.

End Cells.

Theorem address_bound s S i : s < S -> i < 4 -> s * 4 + i < S * 4.
Proof.
  intros hs hi. eapply Nat.lt_le_trans.
  - exact (proj1 (Nat.add_lt_mono_l _ _ (s*4)) hi).
  - rewrite <- Nat.mul_succ_l. exact (Nat.mul_le_mono_r _ _ _ hs).
Qed.

Theorem payload S P bytes : S < P -> 0 < bytes -> S * bytes < P * bytes.
Proof. intros cap pos. now apply Nat.mul_lt_mono_pos_r. Qed.

(* Compute large constants using binary naturals. *)
Open Scope N_scope.

Theorem page_bytes : 4 * 2 * 2 * (256 + 4 * 2) = 4224.
Proof. reflexivity. Qed.

Theorem example_bytes :
    4 * 32768 = 131072 /\ 4 * 5120 = 20480 /\
    10 * 32768 * 4224 = 1384120320 /\ 10 * 5120 * 4224 = 216268800.
Proof. repeat split; reflexivity. Qed.

Theorem two_query_capacity a b : a <= 2051 -> b <= 2051 ->
    a+b <= 4102 /\ a+b <= 5120.
Proof.
  intros ha hb. assert (h : a+b <= 4102) by exact (N.add_le_mono _ _ _ _ ha hb).
  split. exact h. apply N.le_trans with 4102. exact h. now apply N.leb_le.
Qed.

(* Upper bound on the sum of row sizes, without any overlap assumption. *)
Fixpoint pages (full extra : nat -> N) (n : nat) : N :=
  match n with
  | O => 0
  | S i => pages full extra i + (full i + extra i)
  end.

Theorem page_ceiling (full extra : nat -> N) (n : nat) :
    (forall i, (i < n)%nat -> full i <= 512 /\ extra i <= 2) ->
    pages full extra n <= N.of_nat n * 514.
Proof.
  induction n as [|n ih]; intro rows.
  - exact (N.le_refl _).
  - rewrite Nat2N.inj_succ, N.mul_succ_l. cbn [pages].
    apply N.add_le_mono.
    + apply ih. intros i hi. apply rows. exact (le_S _ _ hi).
    + destruct (rows n (le_n _)) as [f e]. exact (N.add_le_mono _ _ _ _ f e).
Qed.

Theorem eight_query_capacity (full extra : nat -> N) (n : nat) :
    N.of_nat n <= 8 ->
    (forall i, (i < n)%nat -> full i <= 512 /\ extra i <= 2) ->
    pages full extra n <= 4112 /\ pages full extra n <= 5120.
Proof.
  intros hn rows.
  assert (h : pages full extra n <= 4112).
  { eapply N.le_trans. exact (page_ceiling _ _ _ rows).
    exact (N.mul_le_mono_r _ _ 514 hn). }
  split. exact h. apply N.le_trans with 4112. exact h. now apply N.leb_le.
Qed.

End KVResidency.

Print Assumptions KVResidency.empty.
Print Assumptions KVResidency.hit_write.
Print Assumptions KVResidency.miss_write.
Print Assumptions KVResidency.write_other.
Print Assumptions KVResidency.write_good.
Print Assumptions KVResidency.placed.
Print Assumptions KVResidency.victim_removed.
Print Assumptions KVResidency.other_kept.
Print Assumptions KVResidency.classify.
Print Assumptions KVResidency.install_good.
Print Assumptions KVResidency.resolved.
Print Assumptions KVResidency.gathered.
Print Assumptions KVResidency.trace_good.
Print Assumptions KVResidency.same_output.
Print Assumptions KVResidency.address_bound.
Print Assumptions KVResidency.payload.
Print Assumptions KVResidency.page_bytes.
Print Assumptions KVResidency.example_bytes.
Print Assumptions KVResidency.two_query_capacity.
Print Assumptions KVResidency.page_ceiling.
Print Assumptions KVResidency.eight_query_capacity.
