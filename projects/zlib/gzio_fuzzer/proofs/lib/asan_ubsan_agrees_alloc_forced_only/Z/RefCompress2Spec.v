(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefCompress2Spec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 17 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/RefCompress2Spec.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition DEFLATE_PROGRESS : Prop :=
  forall (s : deflate_state) (zc : ZCall) (flush : Z),
    INV s /\ ds_strategy s = 0 -> dreach s -> dcall_wf zc ->
    (flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < zlength (zc_input zc))) ->
    zr_rc (snd (deflate_m s zc flush)) = Z_OK ->
    0 < zr_consumed (snd (deflate_m s zc flush)) + zlength (zr_output (snd (deflate_m s zc flush))).
