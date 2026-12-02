(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  Q6HuffResidue ZReproQ6S GtLenFastLeg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtHuffFixed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtLenFastLeg14 Q6HuffResidue14 ZReproQ6S14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Theorem zr_huff_fixed_holds14 : ZrHuffFixedLeg14.
Proof.
  exact (zr_fixed_canonical14 zr_len_fast_leg_holds14).
Qed.

