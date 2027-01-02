(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from [lib/PerFun/asan_agrees_alloc_forced_only/TopsAsan]: the same walk, with the exit
    codes that the model's own exits have. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopsAsan.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TopsAsan.asan_halts_holds.
Qed.
