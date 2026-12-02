(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require StdioFiles RDriver_kit GzCallConcU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzSspLaw.
  Context {rc : runConstT}.

   
  Definition GZ_RHEAP_SSPU (RHEAP : PState -> list block -> mem -> Prop) : Prop :=
    forall st LB m, RHEAP st LB m -> exists canary, StdioFiles.ssp_cells m canary.

   
  Lemma gzc_rheap_sspU : GZ_RHEAP_SSPU GzCallConcU.gzc_RHEAPU.
  Proof using.
    intros st LB m H. eexists. exact (RDriver_kit.RHEAP_ssp st LB m H).
  Qed.
End GzSspLaw.
