(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  Q6HuffResidue ZReproQ6S GtLenFastLeg.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Theorem zr_huff_fixed_holds : ZrHuffFixedLeg.
Proof.
  exact (zr_fixed_canonical zr_len_fast_leg_holds).
Qed.

Print Assumptions zr_huff_fixed_holds.
