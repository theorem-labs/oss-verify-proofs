(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMalloc_iface RMalloc_ifaceP GzCallP.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Section GzRheapRo.
  Variable psegsS : list Segment.
  Variable RHEAP : PState -> list block -> mem -> Prop.

  Definition GZ_RHEAP_NOT_RO : Prop :=
    forall (st : PState) (LB : list block) (m : mem) (a : Z),
      RHEAP st LB m -> GzCallP.gz_in_blks LB a -> Mem.ro_addr psegsS (Z_to_bv 64 a) = false.
End GzRheapRo.

 
Section GzRheapRoP.
  Context {rc : runConstT}.

  Lemma gzc_rheap_not_ro : GZ_RHEAP_NOT_RO DPSImg.psegsS RMalloc_iface.RHEAP.
  Proof.
    intros st LB m a H (k & Hk & Ha).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H Hk) as (A0 & _ & N0 & RA & IMG).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DPSImg.p_ro_addr. rewrite unsigned_lit by lia.
    destruct (Z.leb_spec AddrPS.img_lo a); destruct (Z.ltb_spec a AddrPS.seg2_lo); cbn; try reflexivity.
    lia.
  Qed.
End GzRheapRoP.
