(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ArmStmtSAU ArmStmtSAUx kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZdKillAU ZiKillAU LibRepA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA7S ZdKillA1S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiEndA3S ZiKillA1S.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrDeflateEndAU DriverAstrInflateEndAU.
Section Kill.
  Context {rc : runConstT}.
  Local Notation LR := DriverAstrRepAU.rep.
  Let HR table m d ps LA LBL := LibRepFullA.librepFullAH table m d ps LA LBL /\ KeepDefsSAU.astr_okSAU m.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSAU.AI_SA.

  Lemma hide_table entry depth frame action pv F i d :
    (forall table, kill_stmtSAU.kill_stmtPSAU (HR table) HP AI entry depth frame action pv F i d) ->
    kill_stmtSAU.kill_stmtPSAU LR HP AI entry depth frame action pv F i d.
  Proof.
    intros run. unfold kill_stmtSAU.kill_stmtPSAU. intros until LBL.
    intros ctx fp (err & vat & vm & wf & chain & scratch & heap & [(table & rep) buffer] & tail).
    intros inv room top sp16 GP TP RA A0 flags locale budget.
    eapply ImplAKit.implMDA_mono.
    - eapply (run table); try eassumption.
      exists err. do 6 (split; [eassumption|]). exact (conj (conj rep buffer) tail).
    - intros r st R ms (kept & ret). split; [exact kept|].
      unfold kill_stmtSAU.kill_postPSAU in ret |- *.
      repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
      destruct ret as (pc & fc0 & (la & lb & er & V & M & W & C & S & Heap2 & [T buffer2] & After) & tail').
      split; [exact pc|]. split; [exact fc0|]. split; [|exact tail'].
      exists la, lb, er. do 6 (split; [eassumption|]). split; [split; [now exists table|exact buffer2]|exact After].
  Qed.

  Variable resv : list (Z * Z).
  Local Ltac kill_law :=
    first [exact LibRepFullA.rep_lawsA_full
          |exact (ZdEndA7S.dend_walkA_ok AI resv AInstanceIshzSAU.AI_SA_free_ishz) |exact (ZiEndA3S.iend_walkA_ok AI resv AInstanceIshzSAU.AI_SA_free_ishz)
          |exact ZdKillA1S.kd_entryA |exact ZiKillA1S.ki_entryA
          |CoreCallsAU.operation_frame |exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok |CoreCallsAU.operation_cell
          |solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]
          |assumption].
  Lemma deflate_fixed table F d i z ds pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_def z ds) ->
    kill_stmtSAU.kill_stmtPSAU (HR table) HP AI kill_stmtSAU.SAU_DEFLATE_END kill_stmtSAU.KILL_STACK_SAU
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKDA resv z ds) pv F i d.
  Proof. intro slot. eapply DriverAstrDeflateEndAU.kill_def_AU; kill_law. Qed.

  Lemma deflate F d i z ds pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_def z ds) ->
    kill_stmtSAU.kill_stmtPSAU LR HP AI kill_stmtSAU.SAU_DEFLATE_END kill_stmtSAU.KILL_STACK_SAU
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKDA resv z ds) pv F i d.
  Proof. intro slot. apply hide_table. intro table. now apply deflate_fixed. Qed.

  Lemma inflate_fixed table F d i z st pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_inf z st) ->
    kill_stmtSAU.kill_stmtPSAU (HR table) HP AI kill_stmtSAU.SAU_INFLATE_END kill_stmtSAU.KILL_STACK_SAU
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKIA resv z st) pv F i d.
  Proof. intro slot. eapply DriverAstrInflateEndAU.kill_inf_AU; kill_law. Qed.

  Lemma inflate F d i z st pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_inf z st) ->
    kill_stmtSAU.kill_stmtPSAU LR HP AI kill_stmtSAU.SAU_INFLATE_END kill_stmtSAU.KILL_STACK_SAU
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKIA resv z st) pv F i d.
  Proof. intro slot. apply hide_table. intro table. now apply inflate_fixed. Qed.
End Kill.
