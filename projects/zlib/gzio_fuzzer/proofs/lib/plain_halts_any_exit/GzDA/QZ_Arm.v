(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/MallocFacts_inv4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module names changed; 7 of its 9 lines of code are new or changed and 352 lines of the source are left out. *)
(** * GzDA.QZ_Arm: K3's per-arm target shape

    [QZ_ARM m f]: a block function [f], called in mode [m] on a state deflate_core can pass it ([BFPRE], gzio's
    sizes, last_flush already set to flush), keeps [QZ], and leaves no pending symbol when it reports block_done.
    The arms: [stored_QZ], [huff_QZ], [rle_QZ], [fast_QZ], [slow_QZ]; the
    composition into [Br_qz.deflate_core_QZ] is in Br_qz. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe RefDeflSafeI1 RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzDA Require Import Br_qzd.
Local Open Scope Z_scope.

Definition QZ_ARM (m : Z) (f : deflate_state -> Z -> deflate_state * block_state) : Prop :=
  forall c0 s flush, BFPRE c0 s flush -> dmode s = m -> QZ s -> ds_last_flush s <> -2 ->
    ds_w_size s = 32768 -> ds_hash_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    QZ (fst (f s flush)) /\ (snd (f s flush) = block_done -> ds_sym_next (fst (f s flush)) = 0).
