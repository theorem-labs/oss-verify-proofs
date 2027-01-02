(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_agrees_alloc_forced_only], from [lib/PerFun/asan_agrees_alloc_forced_only/TopsAsan]: the walks of
    both programs over one model of the harness. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopsAsan.

Theorem asan_agrees_alloc_forced_only_holds : Statements.asan_agrees_alloc_forced_only.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TopsAsan.asan_agrees_alloc_forced_only_holds.
Qed.
