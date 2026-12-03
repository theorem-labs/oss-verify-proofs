(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap LibBlkMapKeep GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzFpKeepSP GzBmapLawsInstP GzFpResultInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzReadFrameHU GzRpresFreshU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface TrampSysStmtSU GzCloseSU GzWriteAtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFreeCalleeSU GzDEndWalkU GzDEndU GzErrorNullAtU GzCloseWWalkU.
Import ListNotations.
Open Scope Z_scope.

Section GzCloseWInstU.
  Context {rc : runConstT}.
  Hypothesis HCLOSE : TrampSysStmtSU.tramp_sys_closeSU_stmt.
  Variables (Dz Tz Dc Tc Tb : Z).
  Hypothesis HBW : 0 <= Dz /\ 0 <= Dc /\ 0 <= Tz /\ 0 <= Tc /\ 0 <= Tb
    /\ Dz + 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S
    /\ Dc + 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S
    /\ Tz <= GzCloseM.GZCLOSE_TICKS_S /\ 8 + Tb <= GzCloseM.GZCLOSE_TICKS_S /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HZERO : @GzWriteAtSU.zzero_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC Dz Tz.
  Hypothesis HCOMP0 : @GzWriteAtSU.zcomp_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    Dc Tc.
  Hypothesis HCOMPB : @GzWriteAtSU.zcomp_at5U_bufs rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    Dc Tb.

   
  Lemma bmap_lookupWU : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (k : block),
    GzCallConcU.gzc_lbl_relU bl LBL -> GzCallConcU.gzc_bmapU bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.
  Proof using.
    intros bl LBL x k R M. rewrite (LibBlkMapKeep.bmap_lookup bl LBL x k R M). discriminate.
  Qed.

  Theorem gzclose_w_instU :
    @GzCloseSU.gzclose_w_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_w GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof using HCLOSE HBW HZERO HCOMP0 HCOMPB.
    pose proof HBW as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    eapply (@GzCloseWWalkU.gzclose_w_walkU rc).
    all: first
      [ exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU | exact GzCallConcU.gzc_rauxv_frameU
      | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU | exact GzCallConcU.gzc_prelro_frameU
      | exact GzRpresLawsU.gz_tls_belowU | exact GzCallConcU.gzc_rpres_stkU | exact GzCallConcU.gzc_rpres_transU
      | exact GzCallConcU.gzc_rpres_weakenU | exact GzCallConcU.gzc_rpres_listU | exact GzCallConcU.gzc_rpres_clientU
      | exact GzCallConcU.gzc_rclient_aboveU | exact GzCallConcU.gzc_prelro_rpresU | exact GzCallConcU.gzc_tls_clientU
      | exact GzCallConcU.gzc_rpres_blkU | exact GzCallConcU.gzc_heap_apart_xsysU | exact GzCallConcU.gzc_rheap_disjU
      | exact GzRpresLawsU.gz_rheap_tls_U | exact GzCallConcU.gzc_rheap_tsysU | exact GzCallConcU.gzc_rauxv_tsysU
      | exact GzCallConcU.gzc_rpres_xU | exact GzCallConcU.gzc_sched_apart_tsysU | exact GzCallConcU.gzc_sched_dstateU
      | exact GzCallConcU.gzc_tsys_belowU
      | exact GzRpresFreshU.gz_rpres_restrictU | exact GzRpresFreshU.gz_rclient_freshU
      | exact bmap_lookupWU
      | exact GzReadFrameHU.gz_defrepC_heap_frame | exact GzReadFrameHU.gz_infrepC_heap_frame
      | exact (GzFpKeepSP.gz_fp_keep_S_of _ GzFpResultU.gz_fp_keepU)
      | exact GzBmapLawsInstP.rheap_nodup_U | exact GzCallConcU.gzc_bmap_keepU | exact GzCallConcU.gzc_rheap_posU
      | exact GzBmapLawsInstP.lbl_named_inst | exact GzFpResultInstP.bmap_inj
      | exact HZERO | exact HCOMP0 | exact HCOMPB | exact HCLOSE
      | exact GzFreeCalleeSU.free_spec_zSU
      | exact (GzDEndU.dend_gz_spec_zSU GzDEndWalkU.DE_STACK_U (Z.le_refl _))
      | exact (GzErrorNullAtU.gz_error_null_spec_zSU_at0
                 (48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK) (Z.le_refl _))
      | idtac ].
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S, GzCloseM.GZCLOSE_TICKS_S,
           GzDEndWalkU.DE_STACK_U, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK in *; lia.
  Qed.
End GzCloseWInstU.
