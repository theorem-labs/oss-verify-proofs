(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproQ6Q W5Bridge.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Theorem zr_len_fast_leg_holds : ZrLenFastLeg.
Proof. exact w5_leg. Qed.

Print Assumptions zr_len_fast_leg_holds.
