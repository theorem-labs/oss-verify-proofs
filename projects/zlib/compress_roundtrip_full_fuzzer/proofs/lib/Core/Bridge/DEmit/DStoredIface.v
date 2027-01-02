(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStoredIface — pair D13 of           [deflate_stored], S5 vs RT
    (statement; [Admitted] until proved, then re-exported here).

    Level 0's block function as compress_fuzzer's one [deflate(Z_FINISH)]
    call reaches it: straight after the zlib header, with no input in the
    window yet ([lookahead = 0], no symbols).  The block states agree and
    the states stay related, as in group M's [dm_deflate_fast]; afterwards
    only the trailer runs, so the last three conclusions are exactly what
    [DZHeader.pair_deflate_trailer] asks for (no [mt_inv] conclusion).

    The S5 premise is [st_inv], not group D's [em_inv]: [em_inv] contains
    [em_core]'s [1 <= ds_level s], which [dst_rel] contradicts at level 0
    (port-small,           ; the first version of this statement,           ,
    was vacuous for that reason).  [st_inv] is the queue / bit buffer /
    stream-count part, which holds at the dispatch after the header's flush.

    Where the two models differ:
    - S5's loop runs [avail_out + 1] trips (group R's
      [IFuelDefl.fuel_deflate_stored]: more fuel changes nothing), RT's
      [avail_out / 5 + 3];
    - the window refill reads the call's input array (S5) against [lastn]
      of the consumed input (RT);
    - M's [dm_read_buf_window] / [dm_read_buf_next_out] relate the two
      [read_buf]s, and [DTrStored] / [BrStored] the stored blocks.

    Ownership: group D (pc-deflate); the proof is port-small's. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStKit Core.Bridge.DEmit.DStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** S5's queue, bit buffer and stream counts at level 0's entry. *)
Definition st_inv (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  ubsan_halts.Z.DeflateState.ds_pending s = 0 /\ ubsan_halts.Z.DeflateState.ds_pending_out s = 0 /\
    ubsan_halts.Z.DeflateState.ds_bi_valid s = 0
  /\ 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32 /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64.

Theorem br_deflate_stored_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> st_inv s ->
  Chunk.dg_level (RtDeflate14.d_cfg t) = 0 -> ubsan_halts.Z.DeflateState.ds_lookahead s = 0 ->
    ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  ubsan_halts.Z.DeflateState.ds_strstart s = 0 -> ubsan_halts.Z.DeflateState.ds_block_start s = 0 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) = fst (RtDeflate14.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) (snd (RtDeflate14.deflate_stored Z_FINISH t))
    pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) = 0
  /\ fp_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH))) <> 0 ->
      room (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) 10).
Proof. intros w m. exact (br_deflate_stored_iface_w w m). Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Theorem br_deflate_stored : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> st_inv s ->
  Chunk.dg_level (RtDeflate14.d_cfg t) = 0 -> ubsan_halts.Z.DeflateState.ds_lookahead s = 0 ->
    ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  ubsan_halts.Z.DeflateState.ds_strstart s = 0 -> ubsan_halts.Z.DeflateState.ds_block_start s = 0 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) = fst (RtDeflate14.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) (snd (RtDeflate14.deflate_stored Z_FINISH t))
    pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) = 0
  /\ fp_ok (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH))) <> 0 ->
      room (fst (ubsan_halts.Z.DeflateBlk.deflate_stored s Z_FINISH)) 10).
Proof.
  intros. first [ eapply (br_deflate_stored_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (br_deflate_stored_g 15 8); via_g_close ].
Qed.
