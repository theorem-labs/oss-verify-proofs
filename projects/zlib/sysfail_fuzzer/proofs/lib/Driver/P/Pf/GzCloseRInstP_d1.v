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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCloseS GzCallConcP GzRepsC GzReadFrameP GzErrNullP
  RMalloc_iface TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiEndWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFreeCalleeP GzIEndP GzCloseRWalkP.
Import ListNotations.
Open Scope Z_scope.

Section GzCloseRInst.
  Context {rc : runConstT}.
  Hypothesis HCLOSE : TrampSysStmtS.tramp_sys_close_stmtS.

   
  Lemma rhinv_bufsC : forall (m : word -> option byte) (L : N -> option block) (p : Z) (g : gzst),
    GzRepsC.gz_rhinvC m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ (exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false).
  Proof.
    intros m L p g (H & _) Hs.
    destruct (GzReadM.gz_rhinv_bufs g H Hs) as (I & O & (z & st & E)).
    split; [exact I|]. split; [exact O|].
    exists z, st. split; [exact E|].
    apply GzCloseRunNoWf.car_check.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & _).
    exact (proj1 (SC z st E)).
  Qed.

   
  Lemma bmap_lookupC : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (k : block),
    GzCallConcP.gzc_lbl_rel bl LBL -> GzCallConcP.gzc_bmap bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.
  Proof.
    intros bl LBL x k R M. rewrite (LibBlkMapKeep.bmap_lookup bl LBL x k R M). discriminate.
  Qed.

  Theorem gzclose_r_inst_d1 :
    @GzCloseS.gzclose_r_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_gzclose_r
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
      GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    refine (@GzCloseRWalkP.gzclose_r_walkP rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
              GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
              GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
              GzCallConcP.gzc_rclient
              GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rauxv_frame
              GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
              GzRpresLawsP.gz_tls_belowP GzCallConcP.gzc_rpres_stk GzCallConcP.gzc_rpres_trans
              GzCallConcP.gzc_rpres_weaken GzCallConcP.gzc_rpres_list GzCallConcP.gzc_rpres_client
              GzCallConcP.gzc_rclient_above GzCallConcP.gzc_prelro_rpres GzCallConcP.gzc_tls_client
              GzCallConcP.gzc_rpres_blk GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rheap_disj
              GzRpresLawsP.gz_rheap_tls_P GzCallConcP.gzc_rheap_tsys GzCallConcP.gzc_rauxv_tsys
              GzCallConcP.gzc_rpres_x GzCallConcP.gzc_sched_apart_tsys GzCallConcP.gzc_sched_dstate
              GzCallConcP.gzc_tsys_below
              RMalloc_iface.RFREE_STACK ZiEndWalkP.IE_STACK_P (48 + RMalloc_iface.RFREE_STACK)
              _ _ _
              GzFreeCalleeP.free_spec_zSP
              (GzIEndP.iend_gz_spec_zSP ZiEndWalkP.IE_STACK_P (Z.le_refl _))
              (GzErrNullP.gz_error_null_spec_zSP (48 + RMalloc_iface.RFREE_STACK) (Z.le_refl _))
              HCLOSE rhinv_bufsC GzReadFrameP.grf_inf_heap_frame_ok bmap_lookupC).
    all: unfold GzCloseS.GZCLOSE_STACK_S, ZiEndWalkP.IE_STACK_P, RMalloc_iface.RFREE_STACK; lia.
  Qed.
End GzCloseRInst.
