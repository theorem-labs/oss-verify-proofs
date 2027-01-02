(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_bound_diff], from [lib/ck/ClsTops]: the classifier program accepts every input, so it rejects
    none. *)
From Stdlib Require Import QArith.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require ClsTops.

Theorem ubsan_bound_diff_holds : Statements.ubsan_bound_diff (0 # 1).
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.ClsTops.ubsan_bound_diff_holds. Qed.
