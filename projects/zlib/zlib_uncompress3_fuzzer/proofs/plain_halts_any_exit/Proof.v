(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts_any_exit], from [lib/PerFun/ck/HaltsCore]: the plain program halts, also in a run where the
    system refuses memory, with any exit code. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require HaltsCore.

Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.HaltsCore.plain_halts_any_exit_holds. Qed.
