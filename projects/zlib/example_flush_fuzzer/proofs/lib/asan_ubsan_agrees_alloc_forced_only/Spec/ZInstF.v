(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApiF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZApiInstF.

Definition the_zapiF : zapiF := ZApiInstF.zinstF.
