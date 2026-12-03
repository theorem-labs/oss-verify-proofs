(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsD BudConcS BlkConcS Keep13S KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC kill_stmtS keep_capS hput_siteS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE RMallocE RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_reset F_tramp_sysm_fd_info.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ser_def_siteS_proof ser_inf_siteS_proof ser_gz_siteS_proof
  ser_fd_siteS_proof ser_rawz_siteS_proof ser_bad_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require u32_siteS_proof flag_siteS_proof stage_siteS_proof hput_siteS_proof
  new_stream_siteS_proof P_take_S P_take_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP ZdLibDP ZdLib3DPok ZdParamsP ZdPblSmallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP ZiMarkPE ZiInit2P ZiApiP ZiGetDictP ZiMarkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS LibRepNoWin13 LR_FD_RANGE_P A_noteGO ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_hputLBS ZtRepArenaBackP ZdKillP ZiKillP AmKillGzX HdNewZSP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU ZdRdiSdU ZdRdiStmtU ZdRdiPostU ZdDeqCopy14U ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_sitePS_proof zlibVersion_seg_r2_proof
  zlibCompileFlags_seg_r2_proof compressBound_seg_r2_proof strlen_spec_r2_proof report_siteGPS_proof keep_siteOS_proof
  note_msg_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT Chk_HdNewT zalloc_siteAS zalloc_siteAS_proof
  LibRepDef2_r2 LibRepDef2_r2_proof LibRepDef_r2_proof LibRepCurDef_r2 LibRepCurDef_r2_proof LibRepBud_r2_proof
  minvc_reframe_hS minvc_reframe_hS_proof deflatePending_siteOS deflatePending_siteOS_proof dsethdr_siteOS
  dsethdr_siteOS_proof cstr_siteO_S cstr_siteO_S_proof zc_libDPS zc_libDPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateInit2_siteOS want_def_site_stmtOS Chk_LR_DBLK_S
  deflateSetDictionary_siteOS deflateSetDictionary_siteOS_proof deflateGetDictionary_siteOS_proof
  deflateTune_siteOS_proof deflateParams_siteOS deflateReset_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_setdict14_r2 LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites Require blk_setdict14_r2_proof blk_params_pm_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf GzqLeafPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_TAIL_REPORT_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A00_proof S_A01_proof S_A03_proof S_A04_proof S_A05_proof
  S_A06_proof S_A07_proof S_A08_proof.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzCompRunNoWf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendCS ZKillPendGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS DPSImg RMalloc_iface RMallocTree RMallocRep SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres KillSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitClosedPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateInit2_siteOS_proof want_def_site_stmtOS_proof
  want_def_tail_stmtOS_proof deflateParams_siteOS_proof deflateReset_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_params_pm_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SrepHaxP HdNewP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtArenaUpP ZCurBridgeP ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLibDP ZdDeflUnionP ZdCopyClosedP ZdParamsP ZdPblSmallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdHzPswU ZdRdiSdStmtU ZdRdiSdU ZdDeqCopy14U ZdRdiCopy14U ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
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

 
#[local] Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.
 
#[local] Ltac zb_t := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof.
#[local] Ltac slotw_t :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SLOTW_T;
  intros m d ps LA LBL s LB blk m' LR HP H0 H16; destruct LR as [HA LX];
  exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_fresh SDEF SINF TREP TFP
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
                  m d ps LA LBL HA s LB blk m' LX HP H0 H16)).

Section ArmsP0008.
  Context {rc : runConstT}.
   
   
  Hypothesis H_GZCLOSE :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR RH.

   
  Lemma asm_kill_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.
  Proof using H_GZCLOSE.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.KillSP.KILL_S_PI H_GZCLOSE).
  Qed.

   
  #[local] Ltac dk := first
    [ exact H_GZCLOSE
    | repkit
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
    | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInitClosedPE.init2_closedPE _)
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_def_pend_okT
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendCS.zkillD_inf_pend_okT
    | (let nb := fresh "nb" in let g := fresh "g" in let OK := fresh "OK" in let FA := fresh "FA" in
       intros nb g OK FA;
       exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendGzS.zkillD_gz_pend_okT_on nb
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK FA))
    | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok
    | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok
    | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx ].

  Lemma asm_dinit2_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateInit2_siteOS.deflateInit2_siteOS_stmt
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def ProgDeps.raw_malloc ProgDeps.raw_free)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf ProgDeps.raw_malloc ProgDeps.raw_free)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz ProgDeps.raw_malloc ProgDeps.raw_free) DR IR RH WH LIBP HPP.
  Proof using H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateInit2_siteOS_proof.deflateInit2_siteOS_proof.
    all: dk.
    all: dk.
  Qed.

   
  Lemma asm_wd_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_site_stmtOS.want_def_site_stmtOS_stmt DR IR RH WH LIBP HPP.
  Proof using H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_site_stmtOS_proof.want_def_site_stmtOS_proof.
    - zb_t.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_tail_stmtOS_proof.want_def_tail_stmtOS_proof.
      + exact asm_dinit2_P.
      + exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
      + exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
  Qed.

   
  Lemma asm_dpar_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateParams_siteOS.deflateParams_siteOS_stmt.
  Proof using.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateParams_siteOS_proof.deflateParams_siteOS_proof
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites.blk_params_pm_r2_proof.blk_params_pm_r2_proof).
  Qed.

   
  #[local] Ltac zk := lazymatch goal with |- ?G => let h := hd G in lazymatch h with
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdDeflUnionP.pbl_small0_stmtP =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_small0_P
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdDeflUnionP.pbl_smallG_stmtP =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_smallG_P
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_apisU =>
        exact (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
              (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiPostU.rdi_sethdr
              (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
              (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.RDI_PARAMS_SWITCH14 =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.rdi_params_switch14
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsP.gsn_stmtP =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsP.gsn_okP
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdStmtU.RDI_SETDICT =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdU.rdi_setdict
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.DEQ_DC14_row =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.RDI_DC14_row =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
    | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyClosedP.PH_DEQ_row =>
        exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
    end end.

   
  Lemma asm_zd2_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_lib2DP SDEF TREP.
  Proof using.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib3DPok.zd_lib3DP_ok.
    all: zk.
  Qed.

   
  #[local] Ltac bk6 :=
    let H := fresh "BK6" in
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS SCP SD SI SG SF 6%N eq_refl) as H;
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep in *;
    intros dd ss BB HB HD _ Hb; exact (H dd ss BB HB HD I Hb).

  

  #[local] Ltac kp := lazymatch goal with
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep] =>
        lazymatch goal with
        | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd] =>
            lazymatch goal with
            | |- context [6%N] => bk6
            | _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_paramsS end
        | |- context [0%N] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)
        | |- context [1%N] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)
        | _ => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity) end
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep] =>
        lazymatch goal with
        | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd] =>
            lazymatch goal with
            | |- context [6%N] => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_setdictS
            | _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_paramsS end
        | |- context [0%N] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)
        | |- context [1%N] => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)
        | _ => (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity) end
    end.

   
  #[local] Ltac pd := lazymatch goal with
     
    | |- forall (_ : Z) (_ : list Z) (_ : Z), _ =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBS.pend_laws_keep_viewS
          with (srep_def := SDEF) (srep_inf := SINF) (trep := TREP) (tfp := TFP)
     
    | |- forall (_ : _) (_ : _) (_ : N) (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
               (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state), _ =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok
    | |- forall (_ : _) (_ : _) (_ : N) (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
               (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state), _ =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok
    | |- forall (_ : _) (_ : _) (_ : N) (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst), _ =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx
     
    | |- forall (_ : _) (_ : _) (_ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState), _ =>
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2_proof.LR_PSD_okP
     
    | |- forall (_ : _ -> _ -> _ -> _ -> _ -> Prop), _ =>
        first [ (intro; zb_t)
              | (let l := fresh "l" in let HF := fresh "HF" in let HV := fresh "HV" in let HA := fresh "HA" in
                 intros l HF HV HA;
                 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.cstr_siteO_S_proof.cstr_siteO_S_gen;
                 first [ exact HF | exact HV | exact HA | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
                       | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof ]) ]
     
    | |- forall _, _ =>
        first [ repkit
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepArenaBackP.trep_arena_back_ok
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.srep_def_rdi_P
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2_proof.SREP_DEF_R4Z_zdP
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2_proof.BYX_trepP
               
              | exact (proj1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst)
              | exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst)
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtArenaUpP.trep_arena_up_ok
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_zs_ok
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_zs_ok
               
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SDC
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SDCF
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SREP_INF_CUR
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZCurBridgeP.SREP_INF_CUR_FRAME ]
    end.

   
  #[local] Ltac pc :=
  lazymatch goal with |- ?G =>
  let h := hd G in
  lazymatch h with
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_S_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FA_READY_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SLOT_DEF_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_slot_def_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZSTRM_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_zstrm_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ARENA_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_SER_NOWIN13_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.lr_ser_nowin13_Pc
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LawTsysS.LR_TSYS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_tsys_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LR_DBLK_S.LR_DBLK_lawS => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_LR_DBLK_S.LR_DBLK_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2.LR_DEF_HN_SET_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2_proof.LR_DEF_HN_SET_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2.LR_DEF_MSG_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef2_r2_proof.LR_DEF_MSG_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_DEF_HN_CLEAR_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.LibRepCur_def_rdi_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2_proof.LibRepCur_def_rdi_r2_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_DEFHDR_ZS_lawS => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.HdNewZSP.lr_slot_defhdr_zs_law
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_DEFHDR_B_lawS => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.HdNewZSP.lr_slot_defhdr_B_law
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FP_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.TREP_FP_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FRAME_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.TREP_FRAME_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SLOTW_T => slotw_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_lib2DP => exact asm_zd2_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BYTES_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS.SREP_DEF_RDI_S =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.srep_def_rdi_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS.minvc_reframe_hS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflatePending_siteOS.deflatePending_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflatePending_siteOS_proof.deflatePending_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocE.rmalloc_stmt_e => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.P_take_S.P_dsl_take_S_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.P_take_S_proof.P_dsl_take_S
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dsethdr_siteOS.dsethdr_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.dsethdr_siteOS_proof.dsethdr_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zc_libDPS.zc_libDPS => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zc_libDPS_proof.zc_libDPS_closed
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt => exact H_GZCLOSE
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_L_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_bufs_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_zero_run_fine_stmt_nowf =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf
  | @eq => reflexivity
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep => kp
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep => kp
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_siteGS.note_siteGS_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt => exact asm_kill_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.want_def_site_stmtOS.want_def_site_stmtOS_stmt => exact asm_wd_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateInit2_siteOS.deflateInit2_siteOS_stmt => exact asm_dinit2_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateParams_siteOS.deflateParams_siteOS_stmt => exact asm_dpar_P
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS.deflateReset_siteOS_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateReset_siteOS_proof.deflateReset_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_body => zb_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_stmt => zb_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS.hput_siteS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zlibVersion_seg_r2.zlibVersion_seg_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zlibVersion_seg_r2_proof.zlibVersion_seg_r2
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zlibCompileFlags_seg_r2_proof.zlibCompileFlags_seg_r2
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.compressBound_seg_r2.compressBound_seg_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.compressBound_seg_r2_proof.compressBound_seg_r2
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2.strlen_spec_r2_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.u32_siteS.P_dsl_u32_S_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.u32_siteS_proof.P_dsl_u32_S
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_TAIL_REPORT.S_TAIL_REPORT_E1_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_TAIL_REPORT_proof.S_TAIL_REPORT_E1_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS.P_dsl_flag_S_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.new_stream_siteS.new_stream_siteS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.new_stream_siteS_proof.new_stream_siteS_gen
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS.note_msg_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_msg_siteOS_proof.note_msg_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateTune_siteOS.deflateTune_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateTune_siteOS_proof.deflateTune_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_stmt.stage_siteS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS.deflateSetDictionary_siteOS_body => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS_proof.dsd_body
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateGetDictionary_siteOS.deflateGetDictionary_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateGetDictionary_siteOS_proof.deflateGetDictionary_siteOS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS.report_siteGPS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS.keep_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS_proof.keep_siteOS_proof_body
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDNEW_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewP.HDNEW_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SREP_HAX_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.zd_libDP => exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLibDP.zd_libDP_ok _)
  | _ => pd
  end end.

   
  #[local] Ltac prods := pc.

  

  #[local] Strategy expand [ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_info_r2
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.Ops.Op0_r2.op_info_r2
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all ].

  Lemma arm_0_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 0%N.
  Proof using rc.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A00_proof.S_A00_proof_lemma.
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_1_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 1%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A01_proof.S_A01_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_3_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 3%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A03_proof.S_A03_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_4_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 4%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A04_proof.S_A04_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH)
           (srep_def := SDEF) (trep := TREP) (tfp := TFP)
           (PS4 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_5_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 5%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A05_proof.S_A05_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH) (srep_def := SDEF).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_6_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 6%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A06_proof.S_A06_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH)
           (PS6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd).
    all: try kp.
    all: try pc.
     
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_adler_ok.
    all: try exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites.blk_setdict14_r2_proof.blk_setdict14_r2_proof.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_7_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 7%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A07_proof.S_A07_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.

  Lemma arm_8_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 8%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A08_proof.S_A08_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH)
           (srep_def := SDEF) (trep := TREP) (tfp := TFP).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.
End ArmsP0008.
