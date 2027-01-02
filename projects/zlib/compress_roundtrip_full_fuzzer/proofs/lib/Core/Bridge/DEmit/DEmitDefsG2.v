(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DEmitDefsG2 — B1 wave (            ,           ): [DEmitDefs.em_inv] at every memory level.

    [em_inv_g m s] is [em_inv] over [DEmitDefsG.em_core_g m] (lit_bufsize [2 ^ (m + 6)], m in 1..9).  It sits here,
    below the DMatch family, so the DMatch walks ([MFast*], [MLazy*], [MHuff], [MRle]) can carry it; [IRelCallG]
    imports it from here.
    - [em_inv_to_g] / [em_inv_of_g]: [em_inv s <-> exists m, 5 <= m <= 9 /\ em_inv_g m s] (both directions);
    - [em_inv_to_g8]: at lit_bufsize 16384 (memory level 8) the witness is 8;
    - [em_inv_g_frame], [em_inv_g_core]: [em_inv_frame] / [em_inv_core]'s general forms.
    NEW; additive.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DEmitDefsG.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition em_inv_g (m : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  em_core_g m s /\ ubsan_halts.Z.DeflateOverlay.nsym s < ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1.

Lemma em_inv_to_g : forall s, em_inv s -> exists m, 5 <= m <= 9 /\ em_inv_g m s.
Proof.
  intros s [H N]. destruct (proj1 (em_core_g_iff s) H) as (m & Hm & G).
  exists m. split; [exact Hm|]. split; [exact G|exact N].
Qed.

Lemma em_inv_of_g : forall m s, 5 <= m -> em_inv_g m s -> em_inv s.
Proof.
  intros m s Hm [G N]. split; [|exact N]. apply (proj2 (em_core_g_iff s)).
  exists m. split; [|exact G]. destruct G as ((Hm2 & _) & _). lia.
Qed.

Lemma em_inv_to_g8 : forall s, em_inv s -> ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 16384 -> em_inv_g 8 s.
Proof.
  intros s [H N] L. split; [|exact N]. split; [split; [lia | rewrite L; reflexivity]|].
  exact (em_core_w_of s H).
Qed.

Lemma em_inv_g_frame : forall m s s', em_view s' = em_view s -> em_inv_g m s -> em_inv_g m s'.
Proof.
  intros m s s' E [H Hn]. split; [exact (em_core_g_frame m s s' E H)|].
  clear H. revert s s' E Hn.
  (* [DEmitDefs]'s Local [em_view_subst], inline *)
  intros s s'; destruct s, s';
  repeat match goal with c : ubsan_halts.Z.DeflateState.cstrm |- _ => destruct c end;
  intros E; unfold em_view in E; cbn in E; injection E; intros; subst.
  assumption.
Qed.

Lemma em_inv_g_core : forall m s, em_inv_g m s -> em_core_g m s.
Proof. intros m s [H _]. exact H. Qed.

(** The memory-level-free form the DMatch walks carry: the level is pinned by S5's geometry
    ([MLzG.s5_geom_g]: lit_bufsize = 2 ^ (m + 6)), so the emitter invariant need not repeat it. *)
Definition em_inv_w (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  em_core_w s /\ ubsan_halts.Z.DeflateOverlay.nsym s < ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1.

Lemma em_inv_w_of : forall s, em_inv s -> em_inv_w s.
Proof. intros s [H N]. split; [exact (em_core_w_of s H) | exact N]. Qed.

Lemma em_inv_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_inv_w s -> em_inv s.
Proof. intros s L [H N]. split; [exact (em_core_of_w s L H) | exact N]. Qed.

Lemma em_inv_w_core : forall s, em_inv_w s -> em_core_w s.
Proof. intros s [H _]. exact H. Qed.

Lemma em_inv_w_frame : forall s s', em_view s' = em_view s -> em_inv_w s -> em_inv_w s'.
Proof.
  intros s s' E [H Hn]. split; [exact (em_core_w_frame s s' E H)|].
  clear H. revert s s' E Hn.
  intros s s'; destruct s, s';
  repeat match goal with c : ubsan_halts.Z.DeflateState.cstrm |- _ => destruct c end;
  intros E; unfold em_view in E; cbn in E; injection E; intros; subst.
  assumption.
Qed.

Lemma em_inv_g_w : forall m s, em_inv_g m s <-> ((1 <= m <= 9 /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 2 ^ (m +
  6)) /\ em_inv_w s).
Proof.
  intros m s. unfold em_inv_g, em_core_g, em_inv_w. split.
  - intros [[A B] C]. split; [exact A | split; assumption].
  - intros [A [B C]]. split; [split; assumption | exact C].
Qed.

(** The emitter invariant BETWEEN calls, level-free ([IRelCall.em_core_b] / [IRelCallL0.em_core_b0] /
    [em_core_bl] over [em_inv_w]); the corollaries to the old forms are [DEmitIfaceGH] / [IRelCallG]'s. *)
Record em_core_b_w (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  ebw_core : em_inv_w (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0);
  ebw_q : 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s
          /\ ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <= arr_len
            (ubsan_halts.Z.DeflateState.ds_pending_buf s)
          /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0) }.

Record em_core_b0_w (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  e0w_level : ubsan_halts.Z.DeflateState.ds_level s = 0;
  e0w_core  : em_core_b_w (ubsan_halts.Z.DeflateState.set_level s 1);
  e0w_sym   : ubsan_halts.Z.DeflateState.ds_sym_next s = 0;
  e0w_biv   : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 }.

Definition em_core_bl_w (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := em_core_b_w s \/ em_core_b0_w s.
