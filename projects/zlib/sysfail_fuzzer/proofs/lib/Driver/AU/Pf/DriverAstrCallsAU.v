(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU LibRepFullA stage_siteSA_stmt stage_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_nsiteS A_nsiteA A_rkzsiteS LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA hgetN_siteSA_proof report_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU LiteralNoteAU CoreCallsAU.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation laws := LibRepFullA.lib_lawsA_full.

Ltac operation_frame := first [exact DriverAstrRepAU.frame|exact DriverAstrRepAU.vm|CoreCallsAU.operation_frame].
Ltac note_laws := first [operation_frame|solve [CoreCallsAU.note_laws]|CoreCallsAU.operation_cell].

Lemma note {rc:runConstT} : A_nsiteS.note_siteA_stmt LR HP AI.
Proof. apply A_nsiteA.note_siteA;note_laws. Qed.
Lemma runtime {rc:runConstT} : LiteralNoteAU.note_site_runtime LR HP AI.
Proof. apply LiteralNoteAU.note_call_runtime;note_laws. Qed.
Lemma literal {rc:runConstT} : LiteralNoteAU.note_site_literal LR HP AI.
Proof. apply LiteralNoteAU.note_call_literal;note_laws. Qed.
Lemma report {rc:runConstT} : A_rkzsiteS.report_siteA_stmt LR HP AI.
Proof. apply report_siteSA_proof.report_siteSA_ok;first [operation_frame|CoreCallsAU.operation_cell|exact note]. Qed.
Lemma get_handle {rc:runConstT} : hgetN_siteSA.hgetN_siteSA_stmt LR HP AI.
Proof. apply hgetN_siteSA_proof.hgetN_siteSA_proof;
  first [operation_frame|CoreCallsAU.operation_cell|exact DriverAstrRepAU.kinds|exact (LibRepA.ll_hp_nzA _ _ laws)]. Qed.
Lemma stage {rc:runConstT} : stage_siteSA_stmt.stage_siteSA_stmt LR HP AI.
Proof.
  apply stage_siteSA_proof.stage_siteSA;try operation_frame.
  all: first [CoreCallsAU.operation_cell|exact (LibRepA.ll_hp_noneA _ _ laws)
    |solve [intros m d ps LA LBL i o bs [obj _];apply (LibRepA.ll_bytesA _ _ laws _ _ _ _ _ _ _ _ obj)]
    |solve [intros m d ps LA LBL e valid i;
      pose proof (DriverAstrRepAU.kinds _ _ _ _ _ _ valid i) as (D & H & N & P & R & B & _);
      exact (conj D (conj H (conj N (conj P (conj R B)))))]].
Qed.
