(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA I_vsnprintf_hAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnpH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA RuntimeInsertionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenNoteSiteA.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.
Definition framing P : Prop := ltac:(let ty:=type of (LR.ll_frameA P LR.hpA) in lazymatch ty with _ -> ?rule=>exact rule end).
Definition vm_change P : Prop := ltac:(let ty:=type of (LR.ll_vmA P LR.hpA) in lazymatch ty with _ -> ?rule=>exact rule end).
Section ReportCall.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
Lemma call P : framing P -> vm_change P -> GzipOpenNoteSiteA.statement P LR.hpA AI.
Proof.
  intros frame vm. apply GzipOpenNoteSiteA.call; first [exact frame|exact vm|
    exact (CalleeSnpH6a.vsnprintf_runH6a_ok I_vsnprintf_hAP.icvsnH_proof)|solve [operation_runtime]|operation_cell].
Qed.
Lemma ordinary : GzipOpenNoteSiteA.statement Full.librepFullA LR.hpA AI.
Proof. apply call;operation_frame. Qed.
Lemma pending kit killD killI killG depth resv P kind o pv n :
  RuntimeInsertionA.pend_lawsA kit killD killI killG Full.librepFullA LR.hpA AI depth resv P kind o pv n ->
  GzipOpenNoteSiteA.statement P LR.hpA AI.
Proof. intros [pos frame vm kinds streams clear kill file];apply call;assumption. Qed.
End ReportCall.
