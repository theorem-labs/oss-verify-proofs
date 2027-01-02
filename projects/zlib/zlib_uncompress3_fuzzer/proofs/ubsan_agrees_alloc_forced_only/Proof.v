(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees_alloc_forced_only], from [lib/PerFun/ck/InstPU]: the walks of both programs over one model
    of the harness. *)
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require InstPU.

Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof.
  exact OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.InstPU.ubsan_agrees_alloc_forced_only_holds.
Qed.
