(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DEmitIfaceGHLB — B2a (            ,           ), floor lowered to 128 by B2b (memory level 1):
    the walks' hypothesis [DEmitIfaceG.em_pairs_w] at lit_bufsize 128, i.e. at every memory level >= 1.

    The six group-D facts come from the generated floor-128 copies [DEmitIfaceLB] / [IRelCallCLB] (                     
    live's proofs, unchanged, over records whose lit_bufsize floor is 128), whose overlay bound is discharged at
    128 and 256 by the B2b LP certificates ([OverlayHoldCert3], [OverlayHoldCert2]), at 512 and 1024 by the lean LP
    certificates ([OverlayHoldCert]) and above by [OverlayLarge].  Here only the record conversions:
    [DEmitDefsG.em_core_w] / [DEmitDefsG2.em_inv_w] / [em_core_b_w] (floor 128) against the copies' records (floor
    128), field by field.  em_pairs_w_512, em_pairs_w_mid (B2a), em_pairs_w_256 and em_pairs_w_lvl2 (      ) keep
    their statements; em_pairs_w_128 and em_pairs_w_lvl1 are new.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.TreeModel ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DEmitDefsG Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DEmitIfaceLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IRelCallLB Core.Bridge.IRelCallCLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma lb_core_of_w : forall s, 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_w s -> DEmitDefsLB.em_core
  s.
Proof. intros s L H. destruct H. constructor; first [assumption | lia]. Qed.

Lemma lb_core_w_of : forall s, DEmitDefsLB.em_core s -> em_core_w s.
Proof. intros s H. destruct H. constructor; first [assumption | lia]. Qed.

Lemma lb_inv_of_w : forall s, 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_inv_w s -> DEmitDefsLB.em_inv s.
Proof. intros s L [H N]. split; [exact (lb_core_of_w s L H) | exact N]. Qed.

Lemma lb_inv_w_of : forall s, DEmitDefsLB.em_inv s -> em_inv_w s.
Proof. intros s [H N]. split; [exact (lb_core_w_of s H) | exact N]. Qed.

Lemma lb_core_b_to_w : forall s, IRelCallLB.em_core_b s -> em_core_b_w s.
Proof.
  intros s H. constructor; [exact (lb_inv_w_of _ (IRelCallLB.eb_core _ H)) | exact (IRelCallLB.eb_q _ H)].
Qed.

Theorem em_pairs_w_128 : em_pairs_w 128.
Proof.
  constructor.
  - intros s t po pi c Hd He L.
    destruct (DEmitIfaceLB.pair_tr_tally_lit s t po pi c Hd (lb_inv_of_w s L He)) as (A1 & A2 & A3 & A4).
    split; [exact A1|]. split; [exact A2|]. split; [exact (lb_core_w_of _ A3)|].
    intros E. exact (lb_inv_w_of _ (A4 E)).
  - intros s t po pi d n Hd He L Hdn.
    destruct (DEmitIfaceLB.pair_tr_tally_dist s t po pi d n Hd (lb_inv_of_w s L He) Hdn) as (A1 & A2 & A3 & A4).
    split; [exact A1|]. split; [exact A2|]. split; [exact (lb_core_w_of _ A3)|].
    intros E. exact (lb_inv_w_of _ (A4 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    destruct (DEmitIfaceLB.pair_flush_block_only s t po pi z Hd (lb_core_of_w s L He) Hfb Hz) as (A1 & A2).
    split; [exact A1|]. intros E. exact (lb_inv_w_of _ (A2 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    destruct (DEmitIfaceLB.pair_flush_block s t po pi z Hd (lb_core_of_w s L He) Hfb Hz) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. intros E. exact (lb_inv_w_of _ (A3 E)).
  - intros s t po pi z Hd He L Hfb Hz.
    exact (lb_core_b_to_w _ (IRelCallCLB.br_flush_block_only_b s t po pi z Hd (lb_core_of_w s L He) Hfb Hz)).
  - intros s t po pi z Hd He L Hfb Hz.
    exact (lb_core_b_to_w _ (IRelCallCLB.pair_flush_block_b s t po pi z Hd (lb_core_of_w s L He) Hfb Hz)).
Qed.

Theorem em_pairs_w_256 : em_pairs_w 256.
Proof. apply (em_pairs_w_mono 128); [lia | exact em_pairs_w_128]. Qed.

Theorem em_pairs_w_512 : em_pairs_w 512.
Proof. apply (em_pairs_w_mono 256); [lia | exact em_pairs_w_256]. Qed.

(** At memory level m >= 3 the walks' hypothesis holds. *)
Corollary em_pairs_w_mid : forall m, 3 <= m -> em_pairs_w (2 ^ (m + 6)).
Proof.
  intros m Hm. apply (em_pairs_w_mono 512); [|exact em_pairs_w_512].
  change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia.
Qed.

(** At memory level m >= 2 the walks' hypothesis holds. *)
Corollary em_pairs_w_lvl2 : forall m, 2 <= m -> em_pairs_w (2 ^ (m + 6)).
Proof.
  intros m Hm. apply (em_pairs_w_mono 256); [|exact em_pairs_w_256].
  change 256 with (2 ^ 8). apply Z.pow_le_mono_r; lia.
Qed.

(** At every memory level m >= 1 (zlib's whole range) the walks' hypothesis holds. *)
Corollary em_pairs_w_lvl1 : forall m, 1 <= m -> em_pairs_w (2 ^ (m + 6)).
Proof.
  intros m Hm. apply (em_pairs_w_mono 128); [|exact em_pairs_w_128].
  change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
Qed.
