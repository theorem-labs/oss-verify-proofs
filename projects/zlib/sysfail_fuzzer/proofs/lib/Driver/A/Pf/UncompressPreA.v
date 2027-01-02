(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmtS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AciRowsSA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Gap Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA LayoutA StackA ShadowA ShadowWrA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA ShadowKitA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcStmtSAE UncompressVersionA.
Import ListNotations.
Local Open Scope Z_scope.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcStmtSAE.
Module U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.ZcStmtSAE.
Module Contract := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.ZcStmtSAE.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAS.

Section Pre.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  Variable resv : list (Z * Z).

  Local Ltac trace_rows :=
    let L := fresh in let ok := fresh in intros L ok; repeat constructor;
    apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Lemma alloc_rows L : ArmStmtSA.atraces_okA L ->
    Forall (fun r => In [ABase.AMALLOC_PC; r] (ABase.al_U L)) U.UNZ_MALLOCS.
  Proof. revert L; trace_rows. Qed.
  Lemma free_rows L : ArmStmtSA.atraces_okA L ->
    Forall (fun r => In [ABase.AFREE_PC; r] (ABase.al_U L)) U.UNZ_FREE_RAS.
  Proof. revert L; trace_rows. Qed.

  Lemma window_trace (two : bool) L : ArmStmtSA.atraces_okA L ->
    forall ret, In ret [AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress2_z + 0x3ec] ->
      In [ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; ret; if two then AddrAS.f_uncompress2 + 0x68 else AddrAS.f_uncompress + 0x48] (ABase.al_U L).
  Proof.
    intros traces ret [<-|[<-|[]]]; destruct two; apply (ArmStmtSA.atraces_inA L _ traces);
      unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Qed.
  Lemma from_frame F fb R d s m c la lbl err ra fc :
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    AM.aresv_ok (ac_L F) resv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + Contract.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    Contract.zc_preA_e AI resv (ac_L F) R d s (ac_lb F ++ la) lbl (ac_fk (arm_ctxA F fb)) m err ra
      (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) U.UNZ_MALLOCS U.UNZ_FREE_RAS U.ZC_VER_U.
  Proof.
    intros ctx top footprint opened reserved free ticks valid even rounding.
    pose proof ctx as (aligned & floor & depth & cap & limit & _ & _ & alloc_top & _ & _ & _ & _ & _ & singleton & _ & _ & _ & _ & _ & traces).
    destruct footprint as (stack_range & stack_shadow & image & image_shadow & fake & _).
    destruct opened as (_ & _ & wf & _ & _ & heap & library & counters & _ & _ & _ & _ & _ & _ & errno & _
      & inv & stack & _ & runtime & zeroes & writes & _ & globals & _).
    cbn [arm_ctxA push_fkA ac_L ac_sp ac_lo ac_lb] in heap, stack, zeroes, writes.
    destruct library as (handles & _ & _ & related & _).
    pose proof (proj1 (proj2 runtime)) as uar.
    destruct (UncompressVersionA.versu_globA m inv (proj1 globals)) as [version version_shadow].
    pose proof (@ATOP_range rc) as lower. unfold ATOP_MIN, ATOP_MAX in lower.
    unfold SA_DS_FRAME in top.
    assert (stack_n : 0 <= ac_s1 F < 2^64) by (unfold ARM_STACK_A in *; lia).
    destruct (stk_split segs m (ac_lo F) (ac_s1 F) (ac_sp F) stack ltac:(unfold ARM_STACK_A in *; lia)) as [slice _].
    unfold Contract.zc_preA_e. rewrite (unsigned_lit (ac_s1 F)) by exact stack_n.
    split; [rewrite <- app_assoc; exact heap|].
    split; [exact reserved|]. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmtS.hook_ciA; repeat split; rewrite AInstanceFSA.AI_SA_aci; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AciRowsSA.covb_ok; vm_compute; reflexivity|]. split; [exact related|]. split; [exact counters|].
    split; [exact (vw_sched32 _ wf)|]. split; [pose proof (vw_alloc_n _ wf); lia|]. split; [exact ticks|].
    split; [exact (vw_cfg _ wf)|]. split; [exact (di_ids _ valid)|]. split; [exact fake|]. split; [exact uar|].
    split.
    { rewrite <- app_assoc. apply (ArmFrameEntSA.sm_free_LBa (arm_ctxA F fb) la lbl 2).
      apply (push_sm_free_neqA F fb 2 SA_DS_FKC); [unfold SA_DS_FKC; lia|exact free]. }
    split; [exact inv|]. split; [exact runtime|]. split; [exact errno|].
    split; [exact slice|]. split; [exact floor|]. split; [unfold HIGHMEM_LO; lia|].
    split; [unfold Contract.ZC_STACK_A, ARM_STACK_A in *; lia|]. split; [lia|].
    split; [clear - aligned top; Z.div_mod_to_equations; lia|].
    split.
    { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub segs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact zeroes]; unfold ARM_STACK_A, Contract.ZC_STACK_A in *; lia. }
    split.
    { unfold stk_shw in *. eapply (ShadowKitA.shw_sub segs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact writes]; unfold ARM_STACK_A, Contract.ZC_STACK_A in *; lia. }
    split; [reflexivity|]. split; [exact even|]. split; [exact rounding|].
    split; [apply alloc_rows; exact traces|]. split; [exact singleton|].
    split; [apply free_rows; exact traces|].
    split; [exact version|]. split; [exact version_shadow|].
    exact (conj stack_range (conj stack_shadow (conj image image_shadow))).
  Qed.
End Pre.
