(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt A_i2wA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

Theorem inflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  A_i2wStmt.inflateInit2_stmtA AInstanceFSA.AI_SA resv.
Proof.
  apply A_i2wA.inflateInit2_A. exact AsanCalleeF6a.asan_memset_run6aF_ok.
Qed.
