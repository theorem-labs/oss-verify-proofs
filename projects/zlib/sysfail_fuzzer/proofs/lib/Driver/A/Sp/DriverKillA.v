(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA ArmStmtSA ArmStmtSAx kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SrepEntryA ZdKillA ZiKillA LibRepA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdEndA7.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiEndA3.
Local Open Scope Z_scope.
Section Kill.
  Context {rc : runConstT}.
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HR := LibRepFullA.librepFullAH.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.

  Lemma hide_table entry depth frame action pv F i d :
    (forall table, kill_stmtSA.kill_stmtPSA (HR table) HP AI entry depth frame action pv F i d) ->
    kill_stmtSA.kill_stmtPSA LR HP AI entry depth frame action pv F i d.
  Proof.
    intros run. unfold kill_stmtSA.kill_stmtPSA. intros until LBL.
    intros ctx fp (err & vat & vm & wf & chain & scratch & heap & (table & rep) & tail).
    intros inv room top sp16 GP TP RA A0 flags locale budget.
    eapply ImplAKit.implMDA_mono.
    - eapply (run table); try eassumption.
      exists err. do 7 (split; [eassumption|]). exact tail.
    - intros r st R ms (kept & ret). split; [exact kept|].
      unfold kill_stmtSA.kill_postPSA in ret |- *.
      repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
      destruct ret as (pc & fc0 & (la & lb & er & V & M & W & C & S & Heap2 & T & After) & tail').
      split; [exact pc|]. split; [exact fc0|]. split; [|exact tail'].
      exists la, lb, er. do 6 (split; [eassumption|]). split; [now exists table|exact After].
  Qed.

  Variable resv : list (Z * Z).
  Local Ltac kill_law :=
    first [exact LibRepFullA.rep_lawsA_full
          |exact (ZdEndA7.dend_walkA_ok AI resv) |exact (ZiEndA3.iend_walkA_ok AI resv)
          |exact SrepEntryA.srep_defA_entryA |exact SrepEntryA.srep_infA_entryA
          |CoreCallsA.operation_runtime |CoreCallsA.operation_cell
          |solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]
          |assumption].
  Lemma deflate_fixed table F d i z ds pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_def z ds) ->
    kill_stmtSA.kill_stmtPSA (HR table) HP AI kill_stmtSA.SA_DEFLATE_END kill_stmtSA.KILL_STACK_SA
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKDA resv z ds) pv F i d.
  Proof. intro slot. eapply ZdKillA.kill_def_A; kill_law. Qed.

  Lemma deflate F d i z ds pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_def z ds) ->
    kill_stmtSA.kill_stmtPSA LR HP AI kill_stmtSA.SA_DEFLATE_END kill_stmtSA.KILL_STACK_SA
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKDA resv z ds) pv F i d.
  Proof. intro slot. apply hide_table. intro table. now apply deflate_fixed. Qed.

  Lemma inflate_fixed table F d i z st pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_inf z st) ->
    kill_stmtSA.kill_stmtPSA (HR table) HP AI kill_stmtSA.SA_INFLATE_END kill_stmtSA.KILL_STACK_SA
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKIA resv z st) pv F i d.
  Proof. intro slot. eapply ZiKillA.kill_inf_A; kill_law. Qed.

  Lemma inflate F d i z st pv :
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_inf z st) ->
    kill_stmtSA.kill_stmtPSA LR HP AI kill_stmtSA.SA_INFLATE_END kill_stmtSA.KILL_STACK_SA
      ArmSpecSA.kill_frame (ZArmsModelSA.ZKIA resv z st) pv F i d.
  Proof. intro slot. apply hide_table. intro table. now apply inflate_fixed. Qed.
End Kill.
