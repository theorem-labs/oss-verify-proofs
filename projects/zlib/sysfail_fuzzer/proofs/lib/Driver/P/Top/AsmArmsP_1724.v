(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP kill_stmtS GzCloseS RF_mallocE RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP ZiMarkPE ZiInit2P ZiInit2PB ZiApiP ZiGetDictP ZiMarkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS ZiStmtDP A_noteGO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require stage_siteS_proof flag_siteS_proof hput_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS_proof LibRepWin_r2_proof want_inf_site_stmtOS_proof
  want_inf_tail_stmtOS_proof inflateMark_siteOS_proof minvc_reframe_hS_proof inflateGetDictionary_siteOS_proof
  report_siteGPS_proof keep_siteOS_proof Chk_HdNewT zalloc_siteAS_proof infhdr_siteOS_proof inflatePrime_sitePS_proof
  inflate_sitePS_closed note_msg_siteOS_proof report_ihdr_siteS_proof LibRepCurInf_r2_proof LibRepCur_r2_proof
  LibRepMsg_r2_proof LibRepRih_r2_proof icopy_call_siteS_proof inflateInit2_siteOS_proof HdNewP HdUpdP SrepHaxP TSyncT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLBS IhdrpP P_isync_siteS ZtLawsPfP ZtRepArenaBackP ISyncSrepS
  TSyncTP HReadTP SyncZsTP ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiApiPE ZiCopyL2PE ZiSyncPE ZiInit2PE ZiCopyClosedP ZiCopyWalkPEProof
  ZiGhPE HookRawPEProof HookRawPProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudConcS BlkConcS ZKillPendCS ZKillPendGzS ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdKillP ZiKillP AmKillGzX KillSP PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg RMalloc_iface RMallocTree RMallocRep SchedRepS AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepHeadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_malloc_spec.

Open Scope Z_scope.

 
#[local] Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_cells_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_begin_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp_tfp_ok ].

 
#[local] Ltac law1 X := first [ exact X | (hnf; intros; eapply X; first [eassumption | repkit])
                              | (eapply X; first [eassumption | repkit]) ].

#[local] Abbreviation HFP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp.
 
#[local] Ltac zstepc := lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS _ _ = _ => reflexivity end.
 
#[local] Ltac keepc := first
  [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity) ].
 
#[local] Ltac lawd := lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_S_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_CLEAR_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_clear_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ARENA_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BEGIN_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_begin_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_EMPTY_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_empty_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_STATICS_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_statics_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FA_READY_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BYTES_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS _ _ _ _ _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZSTRM_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SLOT_DEF_lawS _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_GZ_lawS _ _ _ _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_DEF_lawS _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_def_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_INF_lawS _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_inf_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_DROP_GZ_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_drop_gz_ok
  end.
#[local] Ltac show k := idtac "ARM" k "OPEN:"; try (match goal with |- ?G => idtac G end).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require keep_cur_infO_P Chk_keep_premsIS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLBSH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A17_proof S_A18_proof S_A19_proof S_A22_proof S_A23_proof S_A24_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof S_A21_proof.

Section DraftArms.
   
   
  Hypothesis H_GZCLOSE : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR RH.
  Section Arms.
    Context {rc : runConstT}.
     
    Definition AMK_DEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof.
    Definition AMK_INF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok SDEF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof.
    Definition AMK_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx SDEF SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
      (H_GZCLOSE rc) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf.
    Definition KILLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.KillSP.KILL_S_PI (H_GZCLOSE rc).
     
     
    Ltac headd := lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_body _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_tail_stmtOS.want_inf_tail_stmtOS_stmt _ _ _ _ _ _ =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_tail_stmtOS_proof.want_inf_tail_stmtOS_proof_body
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS.inflateInit2_siteOS_stmt _ _ _ _ _ _ _ _ _ =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS_proof.inflateInit2_siteOS_proof
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateInit2_stmtP_e _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInit2PE.init2_P_e_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateCopy_stmtP_e _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiCopyL2PE.zi_copy_P_e
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateSync_stmtP_e _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSyncPE.zi_sync_P_e_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateGetHeader_stmtP_e _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiGhPE.zi_gh_P2_e
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.inflateMark_stmtP_e _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiMarkPE.mark_P_e
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_siteGS.note_siteGS_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rmalloc_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDNEW_T _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewP.HDNEW_T_inst
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDUPD_T _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdUpdP.HDUPD_T_inst
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SREP_HAX_T _ _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SLOTW_T _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.SLOTW_T_inst
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.TSyncT.TSYNC_T _ _ _ =>
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.TSyncTP.tsync_t_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.hrep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepHeadP.asm_hrep_head_rep_ex)
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HReadT.HREAD_T _ _ _ _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.HReadTP.hread_t_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SyncZsT.SLOTSYNC_ZS_T _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.SyncZsTP.lr_slotsync_zs_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt _ _ =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proof.LibRepCur_inf_cnt_r2_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.zi_libDP _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.mkZiLibDP;
          [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInit2PB.init2_P_ok | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiApiP.prime_P
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiGetDictP.getdict_P | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiMarkP.mark_P ]
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ISyncSrepS.SREP_INF_CUR_stmt _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ISyncSrepS.srep_inf_cur_S
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ISyncSrepS.SREP_INF_TIN_stmt _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ISyncSrepS.srep_inf_tin_S
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SLOT_INF_lawS _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SLOT_INFHDR_lawS _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_infhdr_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawP.zalloc_hook_denied => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zalloc_hook_denied_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawP.zfree_hook_raw => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zfree_hook_raw_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPE.zalloc_hook_grantedE => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPEProof.zalloc_hook_grantedE_ok
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiCopyWalkPE.copy_walkP23_e => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiCopyWalkPEProof.copy_walkP23_e_proof
      end.
    Ltac subd := repeat (first
      [ headd
      | exact AMK_DEF | exact AMK_INF | exact AMK_GZ | exact KILLP
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_def_pend_okT
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_inf_pend_okT
      | exact (fun nb => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.zkillD_gz_pend_okT_on nb
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf)
      | exact asm_srep_inf_mono
      | exact (proj1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst) | exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst)
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtLawsPfP.trep_win_get_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtLawsPfP.trep_win_set_ok
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtLawsPfP.trep_win_tfp_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepArenaBackP.trep_arena_back_ok
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_msg_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_cur_ok
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_cur_frame_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_zs_ok
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_zs_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepRih_r2_proof.rih_cells_of_trep
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiApiPE.prime_P_e
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiCopyClosedP.ranges_lt_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)
      | lawd | repkit ]).     
    Ltac lawp := first [ lawd | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok; subd) | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_infhdr_ok; subd) ].
    Ltac keepd1 := lazymatch goal with
      | |- forall (HA : Z -> option Z) (kind : Z), _ =>
          let H := fresh "HA" in intros H; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBSH.pend_laws_keep_viewSH; subd
      | |- forall (HA : Z -> option Z), _ =>
          let H := fresh "HA" in intros H; first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_keep_premsIS.CUR_CELLS_ok
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_keep_premsIS.CUR_FRAME_ok | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_keep_premsIS.ZB_ok
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_keep_premsIS.SLOTW_ok | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_keep_premsIS.HPUTK_ok ]; subd
      | _ => subd end.

     
    Lemma arm_17_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 17%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A17_proof.S_A17_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBS.pend_laws_keep_viewS; subd).
      - zstepc.
      - keepc.
      - keepc.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateGetDictionary_siteOS_proof.inflateGetDictionary_siteOS_proof with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := HFP); subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS_proof.keep_siteOS_proof_body; subd).
    Qed.

     
    Lemma arm_18_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 18%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A18_proof.S_A18_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP SINF TREP TFP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.TREP_FP_T_inst; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.SLOTW_T_inst; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.IhdrpP.ihdrp_ok; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - zstepc.
      - keepc.
      - keepc.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.infhdr_siteOS_proof.infhdr_siteOS_proof with (srep_def := SDEF) (hfp := HFP) (hrepH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.hrep) (hfpH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.hfp); subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    Qed.

     
    Lemma arm_19_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 19%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A19_proof.S_A19_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP SINF TREP TFP HFP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - zstepc.
      - keepc.
      - keepc.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflatePrime_sitePS_proof.inflatePrime_sitePS_proof; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    Qed.

     
    Lemma arm_20_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 20%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A20_proof.S_A20_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP SINF TREP TFP HFP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflate_sitePS_closed.inflate_sitePS_closed; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_ihdr_siteS_proof.report_ihdr_siteS_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_cur_infO_P.keep_cur_infO_P; keepd1).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_cells_r2_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_frame_r2_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2_proof.LibRepCur_inf_cnt_r2_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepRih_r2_proof.LR_RIH_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBS.pend_laws_keep_viewS; subd).
      - zstepc.
      - keepc.
      - keepc.
    Qed.

     
    Lemma arm_21_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 21%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A21_proof.S_A21_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateMark_siteOS_proof.inflateMark_siteOS_proof with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := HFP); subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      - zstepc.
      - keepc.
      - keepc.
    Qed.

     
    Lemma arm_22_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 22%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A22_proof.S_A22_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_isync_siteS.P_isync_siteS_proof with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := HFP); subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCur_r2_proof.LibRepCur_inf_cells_r2_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCur_r2_proof.LibRepCur_inf_frame_r2_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof.
      - zstepc.
      - keepc.
      - keepc.
    Qed.

     
    Lemma arm_23_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 23%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A23_proof.S_A23_proof rc ZS KD KI KG SD SI SG SF LIBP HPP DR IR RH WH).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - zstepc.
      - keepc.
      - keepc.
      - exact KILLP.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.icopy_call_siteS_proof.icopy_call_siteS_proof; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    Qed.

     
    Lemma arm_24_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 24%N.
    Proof.
      eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A24_proof.S_A24_proof rc ZS KD KI KG SD SI SG SF LIBP HPP).
      - lawp.
      - lawp.
      - lawp.
      - lawp.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepWin_r2_proof.LR_LBL_REL_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepWin_r2_proof.LR_WIN_GET_ok; subd).
      - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepWin_r2_proof.LR_WIN_SET_ok; subd).
      - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zib_libDPS_proof.zib_libDPS_proof.
      - zstepc.
      - keepc.
      - keepc.
    Qed.
  End Arms.
End DraftArms.
