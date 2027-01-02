(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6TblChain
  GtCodesBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import KeyCodes.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Theorem zr_codes_fetch_res_holds : ZrCodesFetchRes.
Proof.
  exact (GtCodesBridge.zr_codes_fetch_res_from_own
           KeyCodes.zr_codes_own_holds).
Qed.

Print Assumptions zr_codes_fetch_res_holds.
