(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_cb_total], from [lib/PerFun/ck/ClsTops]: the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require ClsTops.

Theorem ubsan_cb_total_holds : Statements.ubsan_cb_total.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.ClsTops.ubsan_cb_total_holds. Qed.
