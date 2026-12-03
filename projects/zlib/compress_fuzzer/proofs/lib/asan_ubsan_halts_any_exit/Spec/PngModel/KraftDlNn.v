(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition DlNn (t : Tree) : Prop := forall i, 0 <= t_len t i.

(** ** 1. The [u16] half -- free, and free without any hypothesis on [v] *)
Lemma u16_nonneg : forall v, 0 <= u16 v.
Proof. intro v. unfold u16. apply Z.mod_pos_bound. lia. Qed.

Lemma DlNn_setlen : forall t i v, DlNn t -> DlNn (t_setlen t i v).
Proof.
  intros t i v H j. unfold t_setlen, t_len. cbn [tr_dl]. unfold zset.
  destruct (Z.eqb j i); [apply u16_nonneg | apply H].
Qed.

Lemma DlNn_setdad : forall t i v, DlNn t -> DlNn (t_setdad t i v).
Proof.
  intros t i v H j. unfold t_setdad, t_len. cbn [tr_dl]. unfold zset.
  destruct (Z.eqb j i); [apply u16_nonneg | apply H].
Qed.

(** ** 2. The FRAME half -- the frequency setters do not touch [tr_dl] at all *)
Lemma DlNn_setfreq : forall t i v, DlNn t -> DlNn (t_setfreq t i v).
Proof. intros t i v H j. unfold t_setfreq, t_len. cbn [tr_dl]. apply H. Qed.

Lemma DlNn_setcode : forall t i v, DlNn t -> DlNn (t_setcode t i v).
Proof. intros t i v H j. unfold t_setcode, t_len. cbn [tr_dl]. apply H. Qed.

(** ** 3. The BASE cases -- the half the header's claim does not reach

    [zlist]'s non-negativity from a decidable check on the literal list.  Proved
    inline rather than imported from [SendTreeRT] for the same reason as [DlNn]:
    this file does not depend on that module. *)
Lemma zlist_nonneg_here : forall l i,
  forallb (Z.leb 0) l = true -> 0 <= zlist l i.
Proof.
  intros l i H. unfold zlist.
  destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin|Hd].
  - apply Z.leb_le. exact (proj1 (forallb_forall (Z.leb 0) l) H _ Hin).
  - rewrite Hd. lia.
Qed.

Lemma DlNn_tzero : DlNn tzero.
Proof. intro i. unfold tzero, t_len. cbn [tr_dl]. unfold zzero, zconst. lia. Qed.

Lemma DlNn_static_ltree : DlNn static_ltree.
Proof.
  intro i. unfold static_ltree, t_len. cbn [tr_dl].
  apply zlist_nonneg_here. vm_compute. reflexivity.
Qed.

Lemma DlNn_static_dtree : DlNn static_dtree.
Proof.
  intro i. unfold static_dtree, t_len. cbn [tr_dl].
  apply zlist_nonneg_here. vm_compute. reflexivity.
Qed.

(** ** 4. AT A STATE -- [DlNn] at every tree kind of one state

    [ts_new]'s [ts_trees] is [fun _ => tzero], so the invariant holds at every
    tree kind at the freshly-allocated state.  This is a CONCRETE discharge of
    the [DlNn] entry premise at the initial state, not a reduction of it. *)
Definition DlNnSt (s : TSt) : Prop := forall k, DlNn (ts_trees s k).

Theorem DlNnSt_ts_new : DlNnSt ts_new.
Proof. intros k i. unfold ts_new. cbn [ts_trees]. apply DlNn_tzero. Qed.

(** [set_tree] preserves the state-level invariant when the tree it installs
    satisfies it -- so a caller threading [DlNnSt] through the deflate loop pays
    one obligation per tree it installs, and nothing per read. *)
Theorem DlNnSt_set_tree : forall k t s,
  DlNnSt s -> DlNn t -> DlNnSt (set_tree k t s).
Proof.
  intros k t s Hs Ht j i. unfold set_tree, set_trees. cbn [ts_trees].
  destruct (Z.eqb j k); [apply Ht | apply Hs].
Qed.

(** And the [DlNn] premise, at the tree [TK_L]. *)
Corollary DlNn_at_TK_L : forall s, DlNnSt s -> DlNn (ts_trees s TK_L).
Proof. intros s H. apply H. Qed.


Print Assumptions u16_nonneg.
Print Assumptions DlNn_setlen.
Print Assumptions DlNn_setdad.
Print Assumptions DlNn_setfreq.
Print Assumptions DlNn_setcode.
Print Assumptions zlist_nonneg_here.
Print Assumptions DlNn_tzero.
Print Assumptions DlNn_static_ltree.
Print Assumptions DlNn_static_dtree.
Print Assumptions DlNnSt_ts_new.
Print Assumptions DlNnSt_set_tree.
Print Assumptions DlNn_at_TK_L.
