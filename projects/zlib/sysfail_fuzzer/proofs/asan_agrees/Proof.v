(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require AsanReadRegistry.

Theorem asan_agrees_holds : Statements.asan_agrees.
Proof. exact AsanReadRegistry.asan_agrees. Qed.
