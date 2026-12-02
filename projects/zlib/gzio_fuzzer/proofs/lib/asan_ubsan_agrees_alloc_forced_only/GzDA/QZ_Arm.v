(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/MallocFacts_inv4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module names changed; 7 of its 9 lines of code are new or changed and 352 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/QZ_Arm.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe RefDeflSafeI1 RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd.
Local Open Scope Z_scope.

Definition QZ_ARM (m : Z) (f : deflate_state -> Z -> deflate_state * block_state) : Prop :=
  forall c0 s flush, BFPRE c0 s flush -> dmode s = m -> QZ s -> ds_last_flush s <> -2 ->
    ds_w_size s = 32768 -> ds_hash_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    QZ (fst (f s flush)) /\ (snd (f s flush) = block_done -> ds_sym_next (fst (f s flush)) = 0).
