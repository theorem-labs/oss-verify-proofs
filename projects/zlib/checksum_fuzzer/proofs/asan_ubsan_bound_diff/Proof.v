(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_bound_diff], from [ck/Inst]: the top of [ck/Tops] for this statement, applied to the walk
    statements it reads. *)
From Stdlib Require Import QArith.
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Inst.

Theorem asan_ubsan_bound_diff_holds : Statements.asan_ubsan_bound_diff (0 # 1).
Proof. exact OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Inst.asan_ubsan_bound_diff_holds. Qed.
