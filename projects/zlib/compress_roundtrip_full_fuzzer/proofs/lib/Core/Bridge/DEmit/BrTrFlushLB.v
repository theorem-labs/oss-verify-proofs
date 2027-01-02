(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                          with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrTrFlush — pair D22 of           [_tr_flush_block], S5 vs RT.

    The statement [BrFlushBlock] (pair D23) builds on.  RT's side
    ([rt_fb], [rt_fb_state]) is in [BrTrFlushDefs], re-exported here; the
    proof is assembled in [BrFbFin] from the tree phase ([BrFbPre]), the
    block's bits ([BrFbEmit]) and the pieces in [BrFbKit].

    The block the two [FLUSH_BLOCK_ONLY]s hand to [_tr_flush_block]: S5
    passes a window OFFSET ([Z.DeflateOverlay.fb_buf], [None] when
    [block_start < 0]) and [stored_len] mod 2^64 ([fb_len]); RT passes the
    window BYTES ([win_take]) and the plain [Z] length, and returns the
    data type separately ([rt_fb]).  Under [em_core] and [fb_lz] the
    length is in [[0, 2^32)], so the two lengths agree. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Bridge.DEmit.BrTrFlushDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrFbFinLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Theorem br_tr_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (ubsan_halts.Z.Trees.tr_flush_block s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
    (ubsan_halts.Z.DeflateOverlay.fb_len s) last) (rt_fb_state t last) pre_out pre_in.
Proof. exact BrFbFinLB.br_tr_flush_block'. Qed.

