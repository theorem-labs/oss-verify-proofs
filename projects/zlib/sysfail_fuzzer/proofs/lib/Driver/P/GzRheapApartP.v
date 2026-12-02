(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP GzRheapApart.
Import ListNotations.
Open Scope Z_scope.

Section GzRheapApartP.
  Context {rc : runConstT}.

  Lemma gz_rheap_imgP : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RMalloc_iface.RHEAP.
  Proof using.
    intros st LB m k HR Ik.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR Ik) as RG.
    unfold RMalloc_iface.rblock_range in RG.
    destruct RG as (_ & _ & _ & _ & [RG|RG]); lia.
  Qed.
End GzRheapApartP.
