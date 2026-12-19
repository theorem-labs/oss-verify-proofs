(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require StartInflateAsan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

Theorem inflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  A_i2wStmt.inflateInit2_stmtA AInstanceFSA.AI_SA resv.
Proof. exact (StartInflateAsan.window resv). Qed.
