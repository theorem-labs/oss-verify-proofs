(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import FreeShadowLaw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt ZdInitTopA2.
Theorem deflate_init_call {rc : runConstT} (resv : list (Z * Z)) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.deflateInit2_stmtA AInstanceFSAU.AI_SA resv.
Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitTopA2.deflateInit2_A. exact free_shadow_driver. Qed.
