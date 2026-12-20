(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require StartDeflateAsan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt.
Theorem deflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_d2wStmt.deflateInit2_stmtA AInstanceFSA.AI_SA resv.
Proof. exact (StartDeflateAsan.lower resv). Qed.
