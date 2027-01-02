(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from [lib/PerFun/ck/InstPU]: the UBSan program's walks, handed to the theorem that both
    builds share. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require InstPU.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.InstPU.ubsan_halts_holds. Qed.
