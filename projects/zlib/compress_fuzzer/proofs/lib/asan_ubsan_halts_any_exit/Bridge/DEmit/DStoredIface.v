(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require DStored.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** S5's queue, bit buffer and stream counts at level 0's entry. *)
Definition st_inv (s : DS.deflate_state) : Prop :=
  DS.ds_pending s = 0 /\ DS.ds_pending_out s = 0 /\ DS.ds_bi_valid s = 0
  /\ 0 <= DS.cs_avail_out (DS.ds_strm s) < 2 ^ 32 /\ 0 <= DS.cs_total_out (DS.ds_strm s)
  /\ DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + arr_len (DS.ds_pending_buf s) < 2 ^ 64.

Theorem br_deflate_stored : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> st_inv s ->
  RC.dg_level (RD.d_cfg t) = 0 -> DS.ds_lookahead s = 0 -> DS.ds_sym_next s = 0 ->
  DS.ds_strstart s = 0 -> DS.ds_block_start s = 0 ->
  bs_of (snd (DB.deflate_stored s Z_FINISH)) = fst (RD.deflate_stored Z_FINISH t)
  /\ dst_rel (fst (DB.deflate_stored s Z_FINISH)) (snd (RD.deflate_stored Z_FINISH t)) pre_out pre_in
  /\ DS.ds_sym_next (fst (DB.deflate_stored s Z_FINISH)) = 0
  /\ fp_ok (fst (DB.deflate_stored s Z_FINISH))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.deflate_stored s Z_FINISH))) <> 0 ->
      room (fst (DB.deflate_stored s Z_FINISH)) 10).
Proof. exact DStored.br_deflate_stored_iface. Qed.
