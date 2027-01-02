(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_cb_total], from [lib/ck/ClsTops]: the classifier program accepts every input. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require ClsTops.

Theorem asan_ubsan_cb_total_holds : Statements.asan_ubsan_cb_total.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.ClsTops.asan_ubsan_cb_total_holds. Qed.
