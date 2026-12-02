(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzRheapRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMalloc_iface RMalloc_ifaceP.
Open Scope Z_scope.

Section GzRheapRoU.
  Context {rc : runConstT}.

  Lemma gzc_rheap_not_roU : GzRheapRoP.GZ_RHEAP_NOT_RO DUSImg.psegsUS RMalloc_iface.RHEAP.
  Proof.
    intros st LB m a H (k & Hk & Ha).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H Hk) as (A0 & _ & N0 & RA & IMG).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DUSImg.p_ro_addr. rewrite unsigned_lit by lia.
    destruct (Z.leb_spec AddrUS.img_lo a); destruct (Z.ltb_spec a AddrUS.seg2_lo); cbn; try reflexivity.
    lia.
  Qed.
End GzRheapRoU.
