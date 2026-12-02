(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzReadCalleeS GzMallocCalleeS GzCloseCalleeS
  GzReadCalleeNS GzReadCalleeMNB GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzBmapLawsInstP GzFpResultInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzOpenSU GzReadSUW GzCallConcU ArmStmtSU GzReadFrameHU
  GzCstoreU GzRheapRoU GzRpresFreshU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU GZ_STR_OUT_RO_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRheapWrU GzLookPfU.

Open Scope Z_scope.

Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.
Module RU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.
Module LP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzLookPfU.
Module RS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadSUW.
Module AU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.
Module IU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.
Module DU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.
Module BM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.

 
Lemma gz_infrepC_wr : forall m L pv z s, RU.gz_infrepC m L pv z s -> wr_at IU.psegsUS m pv 112.
Proof.
  intros m L pv z s [HA H].
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf_hz_wr _ _ _ m L HA pv z s H).
Qed.

Section GzLookConcU.
  Context {rc : runConstT}.

   
  Variables (F : AU.actxSU) (LA : list block).
   
  Variables GZLOOK_DEPTH_SU GZAVAIL_DEPTH_SU D_gzerr TMALLOC_STACK_S FREE_STACK_S IINIT2_STACK_S IINIT2_TICKS_S
            IRESET_STACK_S MEMCPY_STACK_S : Z.
   
  Hypothesis HD_MALLOC : 0 <= TMALLOC_STACK_S /\ 32 + TMALLOC_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_FREE : 0 <= FREE_STACK_S /\ 32 + FREE_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_IINIT2 : 0 <= IINIT2_STACK_S /\ 32 + IINIT2_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_IRESET : 0 <= IRESET_STACK_S /\ 32 + IRESET_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_MEMCPY : 0 <= MEMCPY_STACK_S /\ 32 + MEMCPY_STACK_S <= GZLOOK_DEPTH_SU.
  Hypothesis HD_AVAIL : 0 <= GZAVAIL_DEPTH_SU /\ 32 + GZAVAIL_DEPTH_SU <= GZLOOK_DEPTH_SU.
  Hypothesis HD_GZERR : 0 <= D_gzerr /\ 32 + D_gzerr <= GZLOOK_DEPTH_SU.
   
  Hypothesis HT_IINIT2 : 0 <= IINIT2_TICKS_S <= 1.
   
  Hypothesis HMALLOC : @GzMallocCalleeS.malloc_spec_zS_stmt rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                         CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U
                         DU.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HIINIT2 : @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                         CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U
                         CU.gzc_bmapU RU.gz_infrepC DU.f_inflateInit2_ DU.a_gz_look_1 IINIT2_STACK_S IINIT2_TICKS_S.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                       CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U
                       CU.gzc_bmapU DU.f_free FREE_STACK_S.
  Hypothesis HIRESET : @GzReadCalleeNS.ireset_gz_spec_zS_stmtN rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                         CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U
                         CU.gzc_bmapU RU.gz_infrepC DU.f_inflateReset IRESET_STACK_S.
  Hypothesis HAVAIL : @RS.gz_avail_stmtSUW2 rc CU.gzc_RHEAPU CU.gzc_rpresU CU.gzc_lbl_relU CU.gzc_sched_repU
                        CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U CU.gzc_rclientU CU.gzc_bmapU
                        RU.gz_defrepC RU.gz_infrepC GZAVAIL_DEPTH_SU.
  Hypothesis HMEMCPY : @GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                         CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U
                         CU.gzc_rclientU DU.f_memcpy MEMCPY_STACK_S.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc IU.psegsUS DU.d_fabsent CU.gzc_RHEAPU CU.gzc_rpresU
                       CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU CU.gzc_rauxv_okU (AU.str_outSU F LA) CU.gzc_RATPU
                       CU.gzc_prelro0U CU.gzc_rclientU DU.f_gz_error CU.gzc_bmapU RU.gz_defrepC RU.gz_infrepC D_gzerr.

   
  Theorem gz_look_walkSU_c :
    @RS.gz_look_stmtSUW2 rc CU.gzc_RHEAPU CU.gzc_rpresU CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU
      CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U CU.gzc_rclientU CU.gzc_bmapU RU.gz_defrepC RU.gz_infrepC
      GZLOOK_DEPTH_SU.
  Proof.
    exact (@LP.gz_look_walkSU rc CU.gzc_RHEAPU CU.gzc_rpresU CU.gzc_lbl_relU CU.gzc_sched_repU CU.gzc_sched_fpU
             CU.gzc_rauxv_okU CU.gzc_RATPU CU.gzc_prelro0U CU.gzc_rclientU CU.gzc_bmapU RU.gz_defrepC RU.gz_infrepC
             (AU.str_outSU F LA)
             GZLOOK_DEPTH_SU GZAVAIL_DEPTH_SU D_gzerr TMALLOC_STACK_S FREE_STACK_S IINIT2_STACK_S IINIT2_TICKS_S
             IRESET_STACK_S MEMCPY_STACK_S
             HD_MALLOC HD_FREE HD_IINIT2 HD_IRESET HD_MEMCPY HD_AVAIL HD_GZERR HT_IINIT2
              
             CU.gzc_rheap_frameU                                                         
             CU.gzc_rheap_belowU                                                         
             CU.gzc_rauxv_frameU                                                         
             CU.gzc_sched_frameU                                                         
             CU.gzc_sched_belowU                                                         
             CU.gzc_prelro_frameU                                                        
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_tls_belowU      
             CU.gzc_rheap_hstoreU                                                        
             CU.gzc_rpres_xU                                                             
             CU.gzc_rauxv_hstoreU                                                        
             CU.gzc_heap_apart_xsysU                                                     
             CU.gzc_rpres_transU                                                         
             CU.gzc_rpres_weakenU                                                        
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_rpres_shiftU    
             CU.gzc_rpres_clientU                                                        
             CU.gzc_rclient_aboveU                                                       
             CU.gzc_rclient_monoU                                                        
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_def_heap_frame_ok   
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzReadFrameHU.grfh_inf_heap_frame_ok   
             CU.gzc_rpres_stkU                                                           
             BM.bmap_In                                                                  
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.bmap_lookup_inst   
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_U      
             CU.gzc_bmap_keepU                                                           
             CU.gzc_prelro_rpresU                                                        
             CU.gzc_tls_clientU                                                          
             CU.gzc_rpres_listU                                                          
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_rheap_tls_U     
             CU.gzc_rheap_disjU                                                          
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCstoreU.gz_rclient_blkU          
             CU.gzc_rheap_posU                                                           
             gz_infrepC_wr                                                               
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBmapHead.gz_bmap_head_bmap    
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GZ_STR_OUT_RO_lawSU.gz_str_out_ro_U F LA)
                                                                                         
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapRoU.gzc_rheap_not_roU       
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRpresFreshU.gz_rpres_restrictU   
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRpresFreshU.gz_rclient_freshU    
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzRheapWrU.gz_rheap_wrU         
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzFpResultInstP.bmap_inj           
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.lbl_named_inst     
             HMALLOC HIINIT2 HFREE HIRESET HAVAIL HMEMCPY HGERR).
  Qed.
End GzLookConcU.
