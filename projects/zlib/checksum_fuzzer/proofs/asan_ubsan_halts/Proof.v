(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from [ck/Inst]: the top of [ck/Tops] for this statement, applied to the walk
    statements it reads. *)
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Inst.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof. exact OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Inst.asan_ubsan_halts_holds. Qed.
