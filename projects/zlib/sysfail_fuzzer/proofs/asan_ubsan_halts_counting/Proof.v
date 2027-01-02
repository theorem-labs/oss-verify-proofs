(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require CombinedRegistry.

Theorem asan_ubsan_halts_counting_holds : Statements.asan_ubsan_halts_counting.
Proof. exact CombinedRegistry.asan_ubsan_halts_counting. Qed.
