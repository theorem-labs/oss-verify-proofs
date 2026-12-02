(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzCompRunNoWf GzReadRunPd GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift KeepGzRdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRun39 GzReadGzreadCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC GzRepsCWQ GzCloseHinvP GzCloseS DPSImg AddrPS
  SchedRepS GzqStmtPS GzReadPW2 GzReadNrPK GzCallConcP GzReadFrameP GzReadTopAt GzRocDS kill_stmtS hput_siteS flag_siteS
  flag_siteS_proof hput_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMallocTree RMallocRep RF_mallocE RF_freeE RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS PSpPres A_noteGO A_hputLBS KillSP ZtRepArenaBackP
  ZdKillP ZiKillP AmKillGzX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS report_siteGPS keep_siteOS hget0_siteS_proof
  report_siteGPS_proof keep_siteOS_static_proof zalloc_siteAS_proof Chk_HdNewT minvc_reframe_hS_proof strlen_spec_r2_proof
  SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface F_vfprintf GzqLeafPf S_A39_proof GzReadNrPK_proof
  Arm39Facts.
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
#[local] Ltac lfr := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok.
#[local] Ltac lvm := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok.
#[local] Ltac lkinds := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok.
#[local] Ltac lhpnz := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok.
#[local] Ltac lhpsome := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok.
#[local] Ltac lhpnone := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok.
#[local] Ltac lrefile := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok.
#[local] Ltac lzt := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok.
#[local] Ltac lblks := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok.
#[local] Ltac larena := law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok.
#[local] Ltac mre := exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof _ _).
#[local] Ltac tw := exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
 
#[local] Ltac hputc := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen;
  [ lfr | lvm | lhpnone | lhpsome | mre ].
 
#[local] Ltac pendc G := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_hputLBS.pend_laws_keep_viewS;
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepArenaBackP.trep_arena_back_ok
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok;
      first [ repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ]
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok;
      first [ repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ]
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx;
      first [ repkit | exact G
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf ] ].
 
#[local] Ltac keepc := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS_static_proof.keep_siteOS_static_proof_body;
  [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof;
      [ lfr | lvm | larena | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e | tw ]
  | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.SLOTW_T_inst _ _ _) ].
 
#[local] Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.

 
Lemma asm_d39_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREADX_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.ARM_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_48 : 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREADX_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_r0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_r48 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P + 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREADX_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_e : 8240 + 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREADX_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.

Section ArmsP39.
  Context {rc : runConstT}.
   
  Hypothesis H_GZCLOSE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
   
  Hypothesis H_GZREAD : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadPW2.gz_read_stmtPW2 rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap DR IR
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gz_read OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P.

  

  #[local] Ltac gzrc := eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadTopAt.gzread_at_P rc)
      with (Dr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P);
    first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SnprintfDynSL_proof.snprintf_dyn_proofSL
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPd.gz_fetch_runPdL
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPd.gz_fetch_runPdS
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadDecompBPf.gz_decomp_user_runPdL_B
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadDecompBPf.gz_decomp_user_runPdS_B
          | exact asm_d39_r0 | exact asm_d39_r48 | exact asm_d39_e | exact H_GZREAD ].
   
  #[local] Ltac nrc := eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzReadNrPK_proof.gzread_nr_specPK rc);
    first [ exact asm_d39_48 | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame ].
   
  #[local] Ltac d39 := lazymatch goal with
    | |- forall _, _ =>
        first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZEA_inst
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZSZ0_inst
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Arm39Facts.errno_rng_of_ztinv
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.Arm39Facts.gzread_bytes39
              | pendc H_GZCLOSE ]
    | |- ?G =>
        let h := hd G in
        lazymatch h with
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS => lfr
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS => lvm
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS => lkinds
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS => lhpnz
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS => lhpsome
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_GZ_lawS => lrefile
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS => lzt
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS => lblks
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt => tw
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_siteGS.note_siteGS_stmt =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS.hget0_siteS_stmt =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS.P_dsl_flag_S_stmt =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S
        | @eq => reflexivity
        | @and => exact asm_d39_le
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep =>
            (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.bud_keep_rdS; lia)
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep =>
            (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.blk_keep_rdS; lia)
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadPW2.gzread_stmtPW2 => gzrc
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadNrPK.gzread_nr_stmtPK => nrc
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPS.gzerror_stmtPS =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzqStmtPS.gzeof_stmtPS =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzeof_stmtPS_proof
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS.report_siteGPS_stmt =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS.keep_siteOS_static_stmt => keepc
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt =>
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.KillSP.KILL_S_PI H_GZCLOSE)
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS.hput_siteS_stmt => hputc
        | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdRun39.gzread_run_stmt =>
            exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
        end
    end.

   
  Lemma arm_39_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 39%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A39_proof.S_A39_proof rc ZS KD KI KG SD SI SG SF LIBP HPP)
      with (GZREADX_DEPTH_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREADX_DEPTH_P).
    all: d39.
  Qed.
End ArmsP39.
