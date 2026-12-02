(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS BudConcS BlkConcS Keep13S KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS SSpFrame ArmStmtS LibRepP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS LibRepNoWin13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites Require blk_prime14_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A09_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A10_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A12_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A14_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A11_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Chk_LR_DBLK_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require KILL_DEF_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require KILL_INF_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepBud_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurDef_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepDef2_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepDef_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepInf_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepMsg_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require compressBound_seg_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require dcopy_call_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateBound_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflatePending_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflatePrime_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateReset_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflate_push_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require inflateInit2_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require inflateInit__siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require inflateReset2_sitePS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require inflateReset_sitePS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require keep_cur_defO_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require minvc_reframe_hS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_msg_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require report_siteGPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_inf_site_stmtOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_inf_tail_stmtOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLBS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_noteGO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require AmKillGzX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_isd_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdKillP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiKillP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepArenaBackP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLib2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLibDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLiftP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiReset2PClosedE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiSetdictPProofE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require hput_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require new_stream_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require stage_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require u32_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_prime14_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiPostTPU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Keep13S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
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
#[local] Ltac lawkit := first
  [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_clear_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_empty_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_statics_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_begin_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.lr_ser_nowin13_Pc ].

 
#[local] Ltac repkit2 := first [ repkit | exact asm_srep_inf_mono
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_zs_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_zs_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_msg_ok
  ].
#[local] Ltac keepc := first
  [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity) | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_13S | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_pushS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_paramsS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.bud_keep_13_trueS | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS; reflexivity)
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity) | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity)
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_13S | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_pushS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_paramsS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_setdictS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.blk_keep_13_trueS
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS; reflexivity) ].
#[local] Ltac lawkit2 := first
  [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_tsys_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_def_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_inf_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_defhdr_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_infhdr_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_drop_gz_ok
  | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slotsync_ok
  ].
#[local] Ltac lawP X := first [ law1 X | (eapply X; try (first [eassumption | repkit2])) | (hnf; intros; eapply X; try (first [eassumption | repkit2])) ].
#[local] Ltac siteP X := (eapply X; try (first [eassumption | repkit2])).
Section ArmsP.
  Context {rc : runConstT}.
   
  Hypothesis H_DC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dcopy_call_siteS.dcopy_call_siteS_stmt KD KI KG DR IR RH WH LIBP HPP.
  Hypothesis H_DPUSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflate_push_siteOS.deflate_push_siteOS_stmt LIBP HPP SDEF.
  Hypothesis H_DRES : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS.deflateReset_siteOS_body LIBP HPP.
  Hypothesis H_GZCLOSE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR RH.
  Hypothesis H_INIT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit2_siteOS.inflateInit2_siteOS_stmt KD KI KG DR IR RH WH LIBP HPP.
  Hypothesis H_INIT_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateInit__siteOS.inflateInit__siteOS_stmt KD KI KG DR IR RH WH LIBP HPP.
  Hypothesis H_KEEP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_cur_defO_stmtS.keep_cur_defO_stmtS_stmt DR IR RH WH LIBP HPP.
  Hypothesis H_KILL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.
  Hypothesis H_LRC_CELLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt LIBP HPP.
  Hypothesis H_LRC_FRAME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt LIBP HPP.
  Hypothesis H_WD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_site_stmtOS.want_def_site_stmtOS_stmt DR IR RH WH LIBP HPP.
  #[local] Ltac smallkit := lazymatch goal with
    | |- context [ArmStmtS.LR_FRAME_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
    | |- context [ArmStmtS.LR_FRAME_S_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
    | |- context [ArmStmtS.LR_VM_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
    | |- context [ArmStmtS.LR_CLEAR_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_clear_ok
    | |- context [ArmStmtS.LR_ARENA_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
    | |- context [ArmStmtS.LR_BEGIN_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_begin_ok
    | |- context [ArmStmtS.LR_EMPTY_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_empty_ok
    | |- context [ArmStmtS.LR_STATICS_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_statics_ok
    | |- context [ArmStmtS.LR_FA_READY_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok
    | |- context [ArmStmtS.LR_BYTES_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
    | |- context [ArmStmtS.LR_KINDS_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
    | |- context [ArmStmtS.LR_HP_NONE_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
    | |- context [ArmStmtS.LR_HP_SOME_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
    | |- context [ArmStmtS.LR_HP_NZ_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
    | |- context [ArmStmtS.LR_ZSTRM_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok
    | |- context [ArmStmtS.LR_SER_NOWIN13_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.lr_ser_nowin13_Pc
    | |- context [ArmStmtS.LR_REFILE_GZ_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
    | |- context [ArmStmtS.LR_REFILE_DEF_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_def_ok
    | |- context [ArmStmtS.LR_REFILE_INF_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_inf_ok
    | |- context [ArmStmtS.LR_SLOT_DEF_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok
    | |- context [ArmStmtS.LR_SLOT_INF_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok
    | |- context [ArmStmtS.LR_SLOT_DEFHDR_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_defhdr_ok
    | |- context [ArmStmtS.LR_SLOT_INFHDR_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_infhdr_ok
    | |- context [ArmStmtS.LR_ZTINV_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
    | |- context [ArmStmtS.LR_BLKS_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
    | |- context [ArmStmtS.LR_DROP_GZ_lawS] => lawP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_drop_gz_ok
    | |- context [zalloc_siteAS.zalloc_siteAS_body] => siteP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof
    | |- context [want_inf_tail_stmtOS.want_inf_tail_stmtOS_stmt] => siteP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_tail_stmtOS_proof.want_inf_tail_stmtOS_proof_body
    | |- context [ZiStmt2DPE.inflateSetDictionary_stmtP_e] => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiSetdictPProofE.zi_setdictP_e (fun fx => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP fx))
    | |- context [F_printf_iface.towrite_stmt] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
    | |- context [minvc_reframe_hS.minvc_reframe_hS_stmt] => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)
    | |- context [note_siteGS.note_siteGS_stmt] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
    | |- context [ZdStmtDP.zd_libDP] => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLibDP.zd_libDP_ok _)
    | |- context [ZiStmt2DPE.inflateReset2_stmtP_e] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiReset2PClosedE.zi_reset2P_e
    | |- context [ZiStmt2DPE.inflateReset_stmtP_e] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiReset2PClosedE.zi_resetH_e
    | |- context [ZdStmt2DP.deflatePrime_stmtP] => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflatePrime_stmtP_r11
    | |- context [ZdRdiStmtU.rdi_apisU] => exact (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiPostU.rdi_sethdr (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_reset OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
    | |- context [Api14.deflatePrime14_m] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib2DP.deq_prime14_okP
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.blk_prime14_r2.blk_prime14_r2_stmt] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites.blk_prime14_r2_proof.blk_prime14_r2_proof
    | |- context [LibRepP.kill_stmtSx _ _ _ _ ArmStmtS.S_DEFLATE_END _ _ _ _ _] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok; try (first [eassumption | repkit2 | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof]))
    | |- context [LibRepP.kill_stmtSx _ _ _ _ ArmStmtS.S_INFLATE_END _ _ _ _ _] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok; try (first [eassumption | repkit2 | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof]))
    | |- context [GzRunNoWf.gz_comp_run_L_stmt_nowf] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
    | |- context [GzRunNoWf.gz_comp_run_bufs_stmt_nowf] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
    | |- context [GzRunNoWf.gz_zero_run_fine_stmt_nowf] => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf
    | |- context [kill_stmtS.kill_stmtPS _ _ ArmStmtS.S_GZCLOSE _ _ _ _ _ _ _] => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok H_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf)
    | _ => first [ repkit2 | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepArenaBackP.trep_arena_back_ok ]
    end.
  Lemma arm_9_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 9%N.
  Proof using H_DRES H_KILL H_WD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A09_proof.S_A09_proof rc ZS KD KI KG SD SI SG SF LIBP HPP DR IR RH WH SDEF).
    25: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    24: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)).    
    23: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflatePrime_siteOS_proof.deflatePrime_siteOS_proof; try (first [eassumption | repkit2]))).    
    22: try (exact H_DRES).    
    21: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflatePending_siteOS_proof.deflatePending_siteOS_proof; try (first [eassumption | repkit2]))).    
    20: try (exact H_WD).    
    19: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    18: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    17: try (exact H_KILL).    
    16: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity)).    
    15: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)).    
    14: try (reflexivity).    
    13: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; try (first [eassumption | repkit2]))).    
    12: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok; try (first [eassumption | repkit2]))).    
    11: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_DEF_UNUSED_ok; try (first [eassumption | repkit2]))).    
    10: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) ]).    
    9: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) ]).    
    8: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) ]).    
    7: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok; try (first [eassumption | repkit2])) ]).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_DRES | exact H_KILL | exact H_WD ].
  Qed.
  Lemma arm_10_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 10%N.
  Proof using H_DPUSH H_GZCLOSE H_KEEP H_KILL H_LRC_CELLS H_LRC_FRAME H_WD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A10_proof.S_A10_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP SDEF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd)).
    33: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)).    
    32: try (exact H_KEEP).    
    31: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof).    
    30: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof).    
    29: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    28: try (exact H_DPUSH).    
    27: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen; try (first [eassumption | repkit2]))).    
    26: try (exact H_WD).    
    25: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_pushS _ _ _ _ _)).    
    24: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_pushS _ _ _ _ _)).    
    23: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2_proof.LR_PSD_okP SINF)).    
    22: try (reflexivity).    
    21: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBS.pend_laws_keep_viewS; try (first [eassumption | repkit2]))).    
    20: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    19: try (exact H_KILL).    
    18: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    17: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) ]).    
    16: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok; try (first [eassumption | repkit2])) ]).    
    15: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; try (first [eassumption | repkit2]))).    
    14: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cnt_r2_ok; try (first [eassumption | repkit2]))).    
    13: try (exact H_LRC_FRAME).    
    12: try (exact H_LRC_CELLS).    
    11: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2_proof.LR_DEF_MSG_ok; try (first [eassumption | repkit2]))).    
    10: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2_proof.LR_DEF_HN_SET_ok; try (first [eassumption | repkit2]))).    
    9: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) ]).    
    8: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) ]).    
    7: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok; try (first [eassumption | repkit2])) ]).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_DPUSH | exact H_GZCLOSE | exact H_KEEP | exact H_KILL | exact H_LRC_CELLS | exact H_LRC_FRAME | exact H_WD ].
  Qed.
  Lemma arm_11_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 11%N.
  Proof using H_KILL H_WD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A11_proof.S_A11 rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
    18: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity)).    
    17: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)).    
    16: try (reflexivity).    
    15: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    14: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    13: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.compressBound_seg_r2_proof.compressBound_seg_r2).    
    12: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateBound_siteOS_proof.deflateBound_siteOS_proof; try (first [eassumption | repkit2]))).    
    11: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflatePending_siteOS_proof.deflatePending_siteOS_proof; try (first [eassumption | repkit2]))).    
    10: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.u32_siteS_proof.P_dsl_u32_S).    
    9: try (exact H_WD).    
    8: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    7: try (exact H_KILL).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_KILL | exact H_WD ].
  Qed.
  Lemma arm_12_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 12%N.
  Proof using H_DC H_KILL H_WD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A12_proof.S_A12_proof rc ZS KD KI KG SD SI SG SF LIBP HPP DR IR RH WH).
    15: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    14: try (exact H_DC).    
    13: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof; try (first [eassumption | repkit2]))).    
    12: try (exact H_WD).    
    11: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    10: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    9: try (exact H_KILL).    
    8: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity)).    
    7: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)).    
    6: try (reflexivity).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_DC | exact H_KILL | exact H_WD ].
  Qed.
  Lemma arm_13_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 13%N.
  Proof using H_DRES H_KILL H_WD.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A13_proof.S_A13_proof rc ZS KD KI KG SD SI SG SF LIBP HPP DR IR RH WH).
    20: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    19: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)).    
    18: try (exact H_DRES).    
    17: try (exact H_WD).    
    16: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    15: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    14: try (exact H_KILL).    
    13: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.blk_keep_13_trueS _ _ _ _ _)).    
    12: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.bud_keep_13_trueS _ _ _ _ _)).    
    11: try (reflexivity).    
    10: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_LR_DBLK_S.LR_DBLK_ok; try (first [eassumption | repkit2]))).    
    9: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cnt_r2_ok; try (first [eassumption | repkit2]))).    
    8: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; try (first [eassumption | repkit2]))).    
    7: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok; try (first [eassumption | repkit2]))).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_DRES | exact H_KILL | exact H_WD ].
  Qed.
  Lemma arm_14_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 14%N.
  Proof using H_INIT2 H_INIT_ H_KILL.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A14_proof.S_A14_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
    16: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)).    
    15: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)).    
    14: try (reflexivity).    
    13: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    12: try (exact H_KILL).    
    11: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof).    
    10: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    9: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    8: try (exact H_INIT_).    
    7: try (exact H_INIT2).    
    6: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.new_stream_siteS_proof.new_stream_siteS_gen; try (first [eassumption | repkit2]))).    
    5: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof LIBP HPP)).    
    4: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_INIT2 | exact H_INIT_ | exact H_KILL ].
  Qed.
  Lemma arm_15_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 15%N.
  Proof using H_INIT2 H_KILL.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A15_proof.S_A15_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP SINF TREP TFP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp)).
    23: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)).    
    22: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)).    
    21: try (reflexivity).    
    20: try (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _)).    
    19: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    18: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateReset2_sitePS_proof.inflateReset2_sitePS_proof; try (first [eassumption | repkit2]))).    
    17: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflateReset_sitePS_proof.inflateReset_sitePS_proof; try (first [eassumption | repkit2]))).    
    16: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; try (first [eassumption | repkit2]))).    
    15: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    14: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    13: try (exact H_KILL).    
    12: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; try (first [eassumption | repkit2]))).    
    11: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepInf_r2_proof.LR_INF_HN_SET_ok; try (first [eassumption | repkit2]))).    
    10: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) ]).    
    9: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    8: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    7: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok; try (first [eassumption | repkit2])) ]).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_inf_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_INIT2 | exact H_KILL ].
  Qed.
  Lemma arm_16_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 16%N.
  Proof using H_INIT2 H_KILL.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A16_proof.S_A16_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP).
    18: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof).    
    17: try (exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof).    
    16: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_isd_siteS_proof.P_isd_siteS_proof; try (first [eassumption | repkit2]))).    
    15: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen; try (first [eassumption | repkit2]))).    
    14: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_inf_site_stmtOS_proof.want_inf_site_stmtOS_proof_body; try (first [eassumption | repkit2]))).    
    13: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)).    
    12: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)).    
    11: try (reflexivity).    
    10: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen; try (first [eassumption | repkit2]))).    
    9: try (exact H_KILL).    
    8: try (first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.towrite_proof_r2_proof.towrite_proof_r2 ]).    
    7: try ((eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok; try (first [eassumption | repkit2]))).    
    6: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok; try (first [eassumption | repkit2])) ]).    
    5: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok; try (first [eassumption | repkit2])) ]).    
    4: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok; try (first [eassumption | repkit2])) ]).    
    3: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok; try (first [eassumption | repkit2])) ]).    
    2: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok; try (first [eassumption | repkit2])) ]).    
    1: try (first [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) | (hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok; try (first [eassumption | repkit2])) ]).    
    all: try smallkit.
    all: try smallkit.
    all: try smallkit.
    all: first [ exact H_INIT2 | exact H_KILL ].
  Qed.
End ArmsP.
