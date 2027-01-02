(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts], from [lib/ck/InstPU]: the plain program's walks, handed to the theorem that both
    builds share. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require InstPU.

Theorem plain_halts_holds : Statements.plain_halts.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.InstPU.plain_halts_holds. Qed.
