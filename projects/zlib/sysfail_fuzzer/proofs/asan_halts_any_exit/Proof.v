(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require AsanReadRegistry.

Theorem asan_halts_any_exit_holds : Statements.asan_halts_any_exit.
Proof. exact AsanReadRegistry.asan_halts_any_exit. Qed.
