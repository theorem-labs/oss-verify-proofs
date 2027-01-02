(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_bound_good], from [ck/Inst]: the top of [ck/Tops] for this statement, applied to the walk
    statements it reads. *)
From Stdlib Require Import QArith.
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Inst.

Theorem ubsan_bound_good_holds : Statements.ubsan_bound_good (0 # 1).
Proof. exact OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Inst.ubsan_bound_good_holds. Qed.
