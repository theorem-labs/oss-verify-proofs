(* SPDX-License-Identifier: MIT *)
(** * GtCodesRes — THE BRIDGE CLOSURE: ZrCodesFetchRes HOLDS.

    [zr_codes_fetch_res_from_own] (GtCodesBridge) applied to
    [zr_codes_own_holds] (KeyCodes, the keystone assembly); both use the
    one [zr_codes_own], in GtCodesBridge.

    NOTE: this file reads entirely at the names of GtCodesBridge. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import Q6TblChain
  GtCodesBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import KeyCodes.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Theorem zr_codes_fetch_res_holds : ZrCodesFetchRes.
Proof.
  exact (GtCodesBridge.zr_codes_fetch_res_from_own
           KeyCodes.zr_codes_own_holds).
Qed.

Print Assumptions zr_codes_fetch_res_holds.
