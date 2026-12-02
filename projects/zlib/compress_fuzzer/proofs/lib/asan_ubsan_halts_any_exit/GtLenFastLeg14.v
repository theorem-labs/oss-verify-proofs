(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproQ6Q W5Bridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtLenFastLeg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import W5Bridge14 ZReproQ6Q14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Theorem zr_len_fast_leg_holds14 : ZrLenFastLeg14.
Proof. exact w5_leg14. Qed.

