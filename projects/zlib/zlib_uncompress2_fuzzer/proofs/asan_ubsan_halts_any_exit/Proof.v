(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts_any_exit], from [lib/asan_ubsan_agrees_alloc_forced_only/TopsAsanUbsan]: the
    program halts, with any exit code, from the walks of both programs. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require TopsAsanUbsan.

Theorem asan_ubsan_halts_any_exit_holds : Statements.asan_ubsan_halts_any_exit.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.TopsAsanUbsan.asan_ubsan_halts_any_exit_holds.
Qed.
