(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts_any_exit], from [lib/PerFun/asan_agrees_alloc_forced_only/TopsAsan]: the program halts, with
    any exit code, from the walks of both programs. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopsAsan.

Theorem asan_halts_any_exit_holds : Statements.asan_halts_any_exit.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TopsAsan.asan_halts_any_exit_holds.
Qed.
