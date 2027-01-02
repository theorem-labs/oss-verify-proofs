(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_ca_total], from [lib/ck/ClsTops]: the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require ClsTops.

Theorem ubsan_ca_total_holds : Statements.ubsan_ca_total.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.ClsTops.ubsan_ca_total_holds. Qed.
