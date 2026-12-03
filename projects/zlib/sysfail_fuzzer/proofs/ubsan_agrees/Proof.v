(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require FrozenUbsan.

Theorem ubsan_agrees_holds : Statements.ubsan_agrees.
Proof. exact FrozenUbsan.ubsan_agrees. Qed.
