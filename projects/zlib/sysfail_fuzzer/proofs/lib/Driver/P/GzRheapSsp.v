(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require StdioFiles RMallocRep RMalloc_iface.
Import ListNotations.
Open Scope Z_scope.

 
Definition GZ_RHEAP_SSP (RHEAP : PState -> list block -> (word -> option byte) -> Prop) : Prop :=
  forall (st : PState) (L : list block) (m : word -> option byte),
    RHEAP st L m -> exists canary : word, StdioFiles.ssp_cells m canary.

Section GzRheapSspP.
  Context {rc : runConstT}.

   
  Lemma gz_rheap_sspP : GZ_RHEAP_SSP RMalloc_iface.RHEAP.
  Proof using.
    intros st L m (stm & LB0 & _ & _ & (_ & _ & (_ & _ & _ & G4 & G5) & _) & _).
    eexists. exact (conj G4 G5).
  Qed.
End GzRheapSspP.
