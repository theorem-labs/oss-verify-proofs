(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from [lib/asan_ubsan_agrees_alloc_forced_only/TopsAsanUbsan]: the same walk, with
    the exit codes that the model's own exits have. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require TopsAsanUbsan.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.TopsAsanUbsan.asan_ubsan_halts_holds.
Qed.
