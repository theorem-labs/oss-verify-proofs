(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk TreeModel DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Export DEmitDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require BrTally BrFlushBlock.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 3.  The statements Bridge/DMatch calls                                    *)
(* ------------------------------------------------------------------------- *)

(** [_tr_tally_lit].  No condition on [c] (both models store
    [c mod 256]).  Proved: [BrTally.br_tr_tally_lit]. *)
Theorem pair_tr_tally_lit : forall s t pre_out pre_in c,
  dst_rel s t pre_out pre_in -> em_inv s ->
  dst_rel (fst (DT.tr_tally_lit s c))
          (RD.setD_ts (snd (RT.tr_tally_lit c (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))) t)
          pre_out pre_in
  /\ snd (DT.tr_tally_lit s c) = fst (RT.tr_tally_lit c (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))
  /\ em_core (fst (DT.tr_tally_lit s c))
  /\ (snd (DT.tr_tally_lit s c) = false -> em_inv (fst (DT.tr_tally_lit s c))).
Proof. exact BrTally.br_tr_tally_lit. Qed.

(** [_tr_tally_dist].  The [dst_rel] half needs nothing of
    [distance]/[length]; [1 <= distance <= 32768] is for [em_core] (a stored
    distance of 0 would read back as a literal and break [freq_hist]).
    Proved: [BrTally.br_tr_tally_dist]. *)
Theorem pair_tr_tally_dist : forall s t pre_out pre_in distance length,
  dst_rel s t pre_out pre_in -> em_inv s -> 1 <= distance <= 32768 ->
  dst_rel (fst (DT.tr_tally_dist s distance length))
          (RD.setD_ts (snd (RT.tr_tally_dist distance length (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))) t)
          pre_out pre_in
  /\ snd (DT.tr_tally_dist s distance length)
     = fst (RT.tr_tally_dist distance length (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))
  /\ em_core (fst (DT.tr_tally_dist s distance length))
  /\ (snd (DT.tr_tally_dist s distance length) = false -> em_inv (fst (DT.tr_tally_dist s distance length))).
Proof. exact BrTally.br_tr_tally_dist. Qed.

(** [FLUSH_BLOCK_ONLY].  When [avail_out] is left non-zero the
    queue has drained and the next block starts empty, so [em_inv] holds
    again. *)
Theorem pair_flush_block_only : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (DL.flush_block_only s last) (RD.flush_block_only last t) pre_out pre_in
  /\ (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last)) <> 0 -> em_inv (DL.flush_block_only s last)).
Proof. exact BrFlushBlock.br_flush_block_only. Qed.

(** [FLUSH_BLOCK]: the same, plus the early-return block state. *)
Theorem pair_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (fst (DB.flush_block s last)) (snd (RD.flush_block last t)) pre_out pre_in
  /\ option_map bs_of (snd (DB.flush_block s last)) = fst (RD.flush_block last t)
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.flush_block s last))) <> 0 -> em_inv (fst (DB.flush_block s last))).
Proof. exact BrFlushBlock.br_flush_block. Qed.
