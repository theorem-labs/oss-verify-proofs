(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_agrees_alloc_forced_only], from
    [lib/PerFun/asan_ubsan_agrees_alloc_forced_only/TopsAsanUbsan]: the walks of both programs over one model of the
    harness. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only Require TopsAsanUbsan.

Theorem asan_ubsan_agrees_alloc_forced_only_holds : Statements.asan_ubsan_agrees_alloc_forced_only.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.TopsAsanUbsan.asan_ubsan_agrees_alloc_forced_only_holds.
Qed.
