(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require CountImages.

Theorem plain_halts_counting_holds : Statements.plain_halts_counting.
Proof. exact (proj1 CountImages.plain_counting_and_any_exit). Qed.
