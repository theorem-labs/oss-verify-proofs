(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees_alloc_forced_only], from [lib/ck/InstPU]: the walks of both programs over one model of
    the harness. *)
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require InstPU.

Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.InstPU.ubsan_agrees_alloc_forced_only_holds. Qed.
