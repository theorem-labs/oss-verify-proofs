(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LawsGlueA A_rkzsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA hgetN_siteSA_proof report_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.

Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Theorem report_call {rc : runConstT} : A_rkzsiteS.report_siteA_stmt LR HP AI.
Proof. apply report_siteSA_proof.report_siteSA_ok; first [operation_frame |operation_cell |exact note_call]. Qed.

Theorem hgetN_call {rc : runConstT} : hgetN_siteSA.hgetN_siteSA_stmt LR HP AI.
Proof.
  apply hgetN_siteSA_proof.hgetN_siteSA_proof.
  all: first [operation_frame |operation_cell
             |exact (LawsGlueA.LR_KINDS_lawA_of _ _ LibRepFullA.lib_lawsA_full)
             |exact (LibRepA.ll_hp_nzA _ _ LibRepFullA.lib_lawsA_full)].
Qed.
