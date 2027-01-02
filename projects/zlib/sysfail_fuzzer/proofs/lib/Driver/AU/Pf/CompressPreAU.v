(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Gap Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA LayoutA StackA ShadowA ShadowWrA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ShadowKitA ArmFrameEntSA GzipInitWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU CompressVersionAU.
Import ListNotations.
Local Open Scope Z_scope.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Contract := CompressClientStmtAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Pre.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Variable resv : list (Z * Z).

  Lemma from_frame F fb R d s m c la lbl err ra fc :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    AM.aresv_ok (ac_L F) resv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + Contract.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    Contract.zc_preA_e AI resv (ac_L F) R d s (ac_lb F ++ la) lbl (ac_fk (arm_ctxA F fb)) m err ra
      (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) Contract.ZC_DMALLOCS Contract.D2W_FREE_RAS_SAE Contract.ZC_VER_C.
  Proof.
    intros ctx top footprint opened reserved free ticks valid even rounding.
    pose proof ctx as (aligned & floor & depth & cap & limit & _ & _ & alloc_top & _ & _ & _ & _ & _ & singleton & _ & _ & _ & _ & _ & traces).
    destruct footprint as (stack_range & stack_shadow & image & image_shadow & fake & _).
    destruct opened as (_ & _ & wf & _ & _ & heap & library & counters & _ & _ & _ & _ & _ & _ & errno & _
      & inv & stack & _ & runtime & zeroes & writes & _ & globals & _).
    cbn [arm_ctxA push_fkA ac_L ac_sp ac_lo ac_lb] in heap, stack, zeroes, writes.
    destruct library as (handles & _ & _ & related & _).
    pose proof (proj1 (proj2 runtime)) as uar.
    destruct (CompressVersionAU.versc_globA m inv (proj1 globals)) as [version version_shadow].
    pose proof (@ATOP_range rc) as lower. unfold ATOP_MIN, ATOP_MAX in lower.
    unfold SAU_DS_FRAME in top.
    assert (stack_n : 0 <= ac_s1 F < 2^64) by (unfold ARM_STACK_A in *; lia).
    destruct (stk_split segs m (ac_lo F) (ac_s1 F) (ac_sp F) stack ltac:(unfold ARM_STACK_A in *; lia)) as [slice _].
    unfold Contract.zc_preA_e. rewrite (unsigned_lit (ac_s1 F)) by exact stack_n.
    split; [rewrite <- app_assoc; exact heap|].
    split; [exact reserved|]. split; [exact GzipInitWalkA.clients|]. split; [exact related|]. split; [exact counters|].
    split; [exact (vw_sched32 _ wf)|]. split; [pose proof (vw_alloc_n _ wf); lia|]. split; [exact ticks|].
    split; [exact (vw_cfg _ wf)|]. split; [exact (di_ids _ valid)|]. split; [exact fake|]. split; [exact uar|].
    split.
    { rewrite <- app_assoc. apply (ArmFrameEntSA.sm_free_LBa (arm_ctxA F fb) la lbl 2).
      apply (push_sm_free_neqA F fb 2 SAU_DS_FKC); [unfold SAU_DS_FKC; lia|exact free]. }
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
    split; [apply GzipInitWalkA.alloc_rows; exact traces|]. split; [exact singleton|].
    split; [apply GzipInitWalkA.free_rows; exact traces|].
    split; [exact version|]. split; [exact version_shadow|].
    exact (conj stack_range (conj stack_shadow (conj image image_shadow))).
  Qed.
End Pre.
