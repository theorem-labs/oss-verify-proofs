(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZArmsModel.    
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF ADslRanges AMallocTailI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA FrameRelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2 A_igdF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require SmOcc6a AsanCalleeR6a HnrEnvA HnrEnvAI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA RelroCellsA ASpMach ASpMachI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_serRawA A_serNoneA A_serInfA A_serDefA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_serWinTopA A_killXS ExitA UnregA A4_zerrA A_stdioExitA.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ErrMsgsTopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdPendingA2 A_dbA ZdGetDictA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require A_pureA A_igdwA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require SmAny6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require LibRepANoWin13.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require MsgsTopTopA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require AsanLawsAI.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
 
Definition EKA : mem -> Prop := ExitA.exit_kitA UnregA.UPRE_A.

 
Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
  exists (lo, hi); split;
    [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
      repeat (first [left; reflexivity | right])
    | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].


Ltac aci_any :=
  first [ aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000))
        | aci_row (AddrA.d___dso_handle) (addr! (AddrA.d___dso_handle + 8))
        | aci_row (AddrA.d___stderr_FILE) (addr! (AddrA.d___stdin_used + 8))
        | aci_row (AddrA.l___start_asan_globals) (addr! (AddrA.d____asan_globals_registered + 8))
        | aci_row (AddrA.d___do_fini____finalized) (addr! (AddrA.d___do_fini____finalized + 1))
        | aci_row (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18))
                  (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
        | aci_row (AddrA.d__ZN6__asanL14mu_for_globalsE) (addr! (AddrA.d__ZN6__asanL14mu_for_globalsE + 8))
        | aci_row (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE)
                  (addr! (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1))
        | aci_row (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrA.d__ZZ8logDWARFE3log + 2))
        | aci_row (addr! (AddrA.d_builtin_tls + 0x20)) (addr! (AddrA.d_builtin_tls + 0x28))
        | aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8))
        | aci_row (AddrA.d_finished_atexit) (addr! (AddrA.d_exit__exit_lock + 8))
        | aci_row (AddrA.d___libc) (addr! (AddrA.d___libc + 0x10))
        | aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)) ].
Ltac discI :=
  first [ exact AsanLawsAI.asan_lawsA_r2_I | exact AsanLawsAI.heapfkI    
        | exact (LibRepA.ll_frameA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_frame_sA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_vmA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_arenaA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_clearA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_beginA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_emptyA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_staticsA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_fa_readyA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_bytesA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_kindsA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_hp_noneA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_hp_someA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_hp_nzA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_zstrmA _ _ ASpMachI.lawsI)
        | exact LibRepFullA.rep_lawsA_full
        | exact (GlobShzTopA.gs_frameTopA ASpMachI.AI_I ASpMachI.aci_I_eq)
        | exact RelroCellsA.got_std_lawA_ok | exact RelroCellsA.stdc_lawA_ok
        | aci_any
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_1
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_2
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_3
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_5
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.FrameRelA.fake_release_AHI
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanLawsAI.fake_flag_AI_of _)
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMallocTailI.AI_tail8 _)
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.HnrEnvA.hnr_law_AI_of _)
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.HnrEnvAI.hnr_env_AI_of _)
         
        | exact ErrMsgsTopA.errmsgs_topA                                     
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd.ZdPendingA2.deflatePending_stmtA_ok      
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd.A_dbA.deflateBound_okA                   
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd.ZdGetDictA2.deflateGetDictionary_stmtA2_ok  
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi.A_pureA.mark_okA                        
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi.A_igdwA.igdw_okA2                       
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok)  
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmAny6a.stack_malloc_any6a_1_I         
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.SmAny6a.stack_malloc_any6a_1_I _)
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi.A_igdF.agdA_ok
        | exact A_serWinTopA.serwin_TopA
        | exact A4_zerrA.zerr_topA
        | exact MsgsTopTopA.msgs_topA
        | exact UnregA.UADDR_A_ok
        | exact UnregA.UPRE_A_frame
        | exact UnregA.unreg_specA
        | exact A_stdioExitA.stdio_exit_proofA
        | exact (GlobShzTopA.ekit_presTopA ASpMachI.AI_I ASpMachI.aci_I_eq)
        | exact LibRepANoWin13.lr_ser_nowin13_A ].

Section ASpMachI3.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  Lemma SR_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_RAW ASpMach.ser_bytes_streamfA.
  Proof. eapply A_serRawA.ser_rawA_stmt. 1-8: discI. all: discI. Qed.    
  Lemma SZ_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_ZBUF ASpMach.ser_bytes_streamfA.
  Proof. eapply A_serRawA.ser_zbufA_stmt. 1-8: discI. all: discI. Qed.    
  Lemma SN_I : ser_none_stmtA LIB LibRepA.hpA AI GSZ.
  Proof. eapply A_serNoneA.ser_noneA_stmt; discI. Qed.
   
  Lemma SI_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_INF (ASpMach.ser_inf_streamfA ZArmsModel.ZSI).
  Proof. eapply A_serInfA.ser_infA; discI. Qed.    
  Lemma SD_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_DEF (ASpMach.ser_def_streamfA ZArmsModel.ZSD).
  Proof. eapply A_serDefA.ser_defA; discI. Qed.    

  Lemma KD_I : forall RESV F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA LIB LibRepA.hpA AI GSZ ASpMach.A_DEFLATE_END_M (zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Proof.
    intros RESV F d i z ds pv H. apply A_killXS.kill_stmtA_of_x; [discI ..|].
    eapply ZdKillA6.kill_def_A; [discI .. | exact H].
  Qed.
  Lemma KI_I : forall RESV F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA LIB LibRepA.hpA AI GSZ ASpMach.A_INFLATE_END_M (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Proof.
    intros RESV F d i z st pv H. apply A_killXS.kill_stmtA_of_x; [discI ..|].
    eapply ZiKillA2.kill_inf_A; [discI .. | exact H].
  Qed.
End ASpMachI3.
