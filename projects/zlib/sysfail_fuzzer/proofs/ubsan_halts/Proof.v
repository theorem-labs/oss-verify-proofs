(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require FrozenUbsan.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof. exact FrozenUbsan.ubsan_halts. Qed.
