(*              B2b (memory level 1): generated copy of live                          with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrTrFlush — pair D22 of           [_tr_flush_block], S5 vs RT.

    The statement [BrFlushBlock] (pair D23) builds on.  RT's side
    ([rt_fb], [rt_fb_state]) is in [BrTrFlushDefs], re-exported here; the
    proof is assembled in [BrFbFin] from the tree phase ([BrFbPre]), the
    block's bits ([BrFbEmit]) and the pieces in [BrFbKit].

    The block the two [FLUSH_BLOCK_ONLY]s hand to [_tr_flush_block]: S5
    passes a window OFFSET ([DeflateOverlayLB.fb_buf], [None] when
    [block_start < 0]) and [stored_len] mod 2^64 ([fb_len]); RT passes the
    window BYTES ([win_take]) and the plain [Z] length, and returns the
    data type separately ([rt_fb]).  Under [em_core] and [fb_lz] the
    length is in [[0, 2^32)], so the two lengths agree. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz plain_halts.Z.DeflateOverlayLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Export BrTrFlushDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require BrFbFinLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Theorem br_tr_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last) (rt_fb_state t last) pre_out pre_in.
Proof. exact BrFbFinLB.br_tr_flush_block'. Qed.

