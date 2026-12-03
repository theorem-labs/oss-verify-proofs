(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt ZdInitTopA2.
Theorem deflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.deflateInit2_stmtA AInstanceFSA.AI_SA resv.
Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitTopA2.deflateInit2_A. Qed.
