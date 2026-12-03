(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap LibBlkMapKeep GzReadM GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzReadFrameHU RMalloc_iface TrampSysStmtSU GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFreeCalleeSU GzIEndU GzErrorNullU GzCloseRWalkU.
Import ListNotations.
Open Scope Z_scope.

Section GzCloseRInstU.
  Context {rc : runConstT}.
  Hypothesis HCLOSE : TrampSysStmtSU.tramp_sys_closeSU_stmt.

   
  Lemma rhinv_bufsCU : forall (m : word -> option byte) (L : N -> option block) (p : Z) (g : gzst),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ (exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false).
  Proof using.
    intros m L p g (H & _) Hs.
    destruct (GzReadM.gz_rhinv_bufs g H Hs) as (I & O & (z & st & E)).
    split; [exact I|]. split; [exact O|].
    exists z, st. split; [exact E|].
    apply GzCloseRunNoWf.car_check.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & _).
    exact (proj1 (SC z st E)).
  Qed.

   
  Lemma bmap_lookupCU : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (k : block),
    GzCallConcU.gzc_lbl_relU bl LBL -> GzCallConcU.gzc_bmapU bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.
  Proof using.
    intros bl LBL x k R M. rewrite (LibBlkMapKeep.bmap_lookup bl LBL x k R M). discriminate.
  Qed.

  Theorem gzclose_r_instU :
    @GzCloseSU.gzclose_r_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_r
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
      GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof using HCLOSE.
    refine (@GzCloseRWalkU.gzclose_r_walkU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
              GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
              GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
              GzCallConcU.gzc_rclientU
              GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rauxv_frameU
              GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
              GzRpresLawsU.gz_tls_belowU GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rpres_transU
              GzCallConcU.gzc_rpres_weakenU GzCallConcU.gzc_rpres_listU GzCallConcU.gzc_rpres_clientU
              GzCallConcU.gzc_rclient_aboveU GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_tls_clientU
              GzCallConcU.gzc_rpres_blkU GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rheap_disjU
              GzRpresLawsU.gz_rheap_tls_U GzCallConcU.gzc_rheap_tsysU GzCallConcU.gzc_rauxv_tsysU
              GzCallConcU.gzc_rpres_xU GzCallConcU.gzc_sched_apart_tsysU GzCallConcU.gzc_sched_dstateU
              GzCallConcU.gzc_tsys_belowU
              RMalloc_iface.RFREE_STACK ZiEndWalkU.IE_STACK_U (48 + RMalloc_iface.RFREE_STACK)
              _ _ _
              GzFreeCalleeSU.free_spec_zSU
              (GzIEndU.iend_gz_spec_zSU ZiEndWalkU.IE_STACK_U (Z.le_refl _))
              (GzErrorNullU.gz_error_null_spec_zSU (48 + RMalloc_iface.RFREE_STACK) (Z.le_refl _))
              HCLOSE rhinv_bufsCU GzReadFrameHU.gz_infrepC_heap_frame bmap_lookupCU).
    all: unfold GzCloseS.GZCLOSE_STACK_S, ZiEndWalkU.IE_STACK_U, RMalloc_iface.RFREE_STACK; lia.
  Qed.
End GzCloseRInstU.
