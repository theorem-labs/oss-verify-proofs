(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from [ck/Inst]: the top of [ck/Tops] for this statement, applied to the walk
    statements it reads. *)
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Inst.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof. exact OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Inst.ubsan_halts_holds. Qed.
