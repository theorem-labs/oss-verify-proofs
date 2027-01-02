(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts_any_exit], from [lib/PerFun/ck/HaltsCore]: the UBSan program halts, also in a run where the
    system refuses memory, with any exit code. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require HaltsCore.

Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.HaltsCore.ubsan_halts_any_exit_holds. Qed.
