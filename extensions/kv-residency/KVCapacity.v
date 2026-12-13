(* Capacity of the serialized resolver. The execution is existential.
   This file does not assert that any specific GPU scheduler finds it.
   Existence of a list of at most n page IDs covering the requests is the
   distinct-page budget. Repeated cells count only once towards that budget. *)
From Coq Require Import List PeanoNat.
Require KVResidency.
Import ListNotations.
Module KVCapacity.
Module V := KVResidency.KVResidency.

Definition valid (pages : nat) (xs : list V.address) :=
  forall a, In a xs -> fst a < pages /\ snd a < 4.

Definition fits (slots : nat) (xs : list V.address) :=
  exists ps : list nat, length ps <= slots /\ forall a, In a xs -> In (fst a) ps.

Theorem trim (key : nat -> option nat) tag (ps : list nat) :
    (forall p, In p ps -> key p <> tag) \/
    exists qs : list nat, length qs < length ps /\
      forall p, In p ps -> key p <> tag -> In p qs.
Proof.
  induction ps as [|p ps ih].
  - left. intros p mem. inversion mem.
  - destruct (V.eqslot (key p) tag) as [eq|ne].
    + right. exists ps. split. exact (le_n _).
      intros q [same|mem] diff. subst. contradiction. exact mem.
    + destruct ih as [no|[qs [lt keep]]].
      * left. intros q [same|mem]. subst. exact ne. exact (no q mem).
      * right. exists (p :: qs). split.
        -- exact (le_n_S _ _ lt).
        -- intros q [same|mem] diff. left. exact same. right. exact (keep q mem diff).
Qed.

(* Constructive finite pigeonhole principle with optional labels. *)
Theorem spare (key : nat -> option nat) (n : nat) (ps : list nat) :
    length ps < n ->
    exists s, s < n /\ forall p, In p ps -> key p <> Some s.
Proof.
  revert ps. induction n as [|n ih]; intros ps room.
  - inversion room.
  - destruct (trim key (Some n) ps) as [no|[qs [lt keep]]].
    + exists n. split. exact (le_n _). exact no.
    + destruct (ih qs (Nat.lt_le_trans _ _ _ lt (le_S_n _ _ room))) as [s [hs free]].
      exists s. split. exact (le_S _ _ hs).
      intros p mem eq. assert (diff : key p <> Some n).
      { pose proof (Nat.lt_neq _ _ hs). congruence. }
      exact (free p (keep p mem diff) eq).
Qed.

(* A missing requested page takes one place in the cover, but no slot. *)
Theorem victim (key : nat -> option nat) n (ps : list nat) p :
    length ps <= n -> In p ps -> key p = None ->
    exists s, s < n /\ forall q, In q ps -> key q <> Some s.
Proof.
  intros room hp absent. destruct (trim key None ps) as [no|[qs [lt keep]]].
  - exfalso. exact (no p hp absent).
  - destruct (spare key n qs (Nat.lt_le_trans _ _ _ lt room)) as [s [hs free]].
    exists s. split. exact hs. intros q mem eq.
    assert (diff : key q <> None) by congruence.
    exact (free q (keep q mem diff) eq).
Qed.

Section Realization.
Variable A : Type.
Variables P S : nat.

Theorem resolve_exists (c : V.cache A) (xs : list V.address) :
    valid P xs -> fits S xs -> exists u, V.resolve A P S c xs u.
Proof.
  induction xs as [|[p i] ys ih]; intros ok [ps [room cover]].
  - exists c. constructor.
  - destruct (ok (p,i) (or_introl eq_refl)) as [hp hi].
    destruct (ih (fun a h => ok a (or_intror h))
      (ex_intro _ ps (conj room (fun a h => cover a (or_intror h))))) as [b r].
    destruct (V.table A b p) as [s|] eqn:look.
    + exists b. exact (V.hit A P S c ys b p i s r hi look).
    + destruct (victim (V.table A b) S ps p room
          (cover (p,i) (or_introl eq_refl)) look) as [s [hs safe]].
      exists (V.install A b p s).
      apply (V.miss A P S c ys b p i s r hi hp hs look).
      exact (fun a h => safe _ (cover a (or_intror h))).
Qed.

Theorem cover_by_length (xs : list V.address) : fits (length xs) xs.
Proof.
  exists (map fst xs). split.
  - rewrite map_length. exact (le_n _).
  - intros a mem. apply in_map. exact mem.
Qed.

Theorem by_length (c : V.cache A) (xs : list V.address) :
    valid P xs -> length xs <= S -> exists u, V.resolve A P S c xs u.
Proof.
  intros ok short. destruct (cover_by_length xs) as [ps [le cover]].
  apply resolve_exists. exact ok. exists ps.
  exact (conj (Nat.le_trans _ _ _ le short) cover).
Qed.

(* Optional padding with 0 is never used to justify any occupied slot. *)
Fixpoint owner (c : V.cache A) s (xs : list V.address) :=
  match xs with
  | [] => 0
  | a :: ys => if V.eqslot (V.table A c (fst a)) (Some s)
               then fst a else owner c s ys
  end.

Theorem owner_hit c xs a s :
    V.good A P S c -> In a xs -> V.table A c (fst a) = Some s ->
    owner c s xs = fst a.
Proof.
  intro g. induction xs as [|b ys ih]; intros mem h.
  - inversion mem.
  - cbn [owner]. destruct (V.eqslot (V.table A c (fst b)) (Some s)) as [hb|ne].
    + exact (V.unique A P S c g _ _ _ hb h).
    + destruct mem as [same|hm]. subst. contradiction. exact (ih hm h).
Qed.

Theorem enumerate (n : nat) (f : nat -> nat) :
    exists ps, length ps <= n /\ forall s, s < n -> In (f s) ps.
Proof.
  exists (map f (seq 0 n)). split.
  - rewrite map_length, seq_length. exact (le_n _).
  - intros s hs. apply in_map. apply in_seq. split. exact (Nat.le_0_l _). exact hs.
Qed.

Theorem necessary c xs : V.good A P S c -> V.ready A c xs ->
    valid P xs /\ fits S xs.
Proof.
  intros g ready. destruct (enumerate S (fun s => owner c s xs)) as [ps [le owners]].
  split.
  - intros a mem. destruct (ready a mem) as [hi [s h]].
    exact (conj (proj1 (V.bounds A P S c g _ _ h)) hi).
  - exists ps. split. exact le.
    intros a mem. destruct (ready a mem) as [_ [s h]].
    specialize (owners s (proj2 (V.bounds A P S c g _ _ h))).
    rewrite (owner_hit c xs a s g mem h) in owners. exact owners.
Qed.

Theorem capacity_iff c xs : V.good A P S c ->
    ((exists u, V.resolve A P S c xs u) <-> valid P xs /\ fits S xs).
Proof.
  intro g. split.
  - intros [u r]. destruct (V.resolved A P S c xs u g r) as [gu [ready _]].
    exact (necessary u xs gu ready).
  - intros [ok fit]. exact (resolve_exists c xs ok fit).
Qed.

Theorem available_output {B D E : Type} c u xs
    (attention : list A -> B) (downstream : D -> B -> E) (z : D) :
    V.good A P S c -> V.trace A P S c u -> valid P xs -> fits S xs ->
    exists v, V.resolve A P S u xs v /\
      option_map (fun ys => downstream z (attention ys)) (V.gather A v xs) =
        Some (downstream z (attention (V.reference A u xs))).
Proof.
  intros g tr ok fit. destruct (resolve_exists u xs ok fit) as [v r].
  exists v. split. exact r.
  exact (V.same_output A P S c u v xs attention downstream z g tr r).
Qed.

End Realization.
End KVCapacity.

Print Assumptions KVCapacity.trim.
Print Assumptions KVCapacity.spare.
Print Assumptions KVCapacity.victim.
Print Assumptions KVCapacity.resolve_exists.
Print Assumptions KVCapacity.cover_by_length.
Print Assumptions KVCapacity.by_length.
Print Assumptions KVCapacity.owner_hit.
Print Assumptions KVCapacity.enumerate.
Print Assumptions KVCapacity.necessary.
Print Assumptions KVCapacity.capacity_iff.
Print Assumptions KVCapacity.available_output.
