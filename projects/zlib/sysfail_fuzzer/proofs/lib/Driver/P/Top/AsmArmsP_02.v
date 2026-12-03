(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsD BudConcS BlkConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP kill_stmtS hput_siteS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE RMallocE RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS_proof stage_siteS_proof hput_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS A_noteGO A_hputLBS ZtRepArenaBackP ZdKillP ZiKillP
  AmKillGzX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require report_siteGPS_proof keep_siteOS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT Chk_HdNewT zalloc_siteAS zalloc_siteAS_proof
  LibRepBud_r2_proof minvc_reframe_hS minvc_reframe_hS_proof zc_libDPS zc_libDPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A02_proof.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS DPSImg RMalloc_iface RMallocTree RMallocRep SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres KillSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SrepHaxP HdNewP.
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

Section ArmsP02.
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

   
  Lemma asm_kill_P2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.
  Proof using H_GZCLOSE.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.KillSP.KILL_S_PI H_GZCLOSE).
  Qed.

   
  #[local] Ltac kp := lazymatch goal with
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep] =>
        (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity)
    | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep] =>
        (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity)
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
     
    | |- forall (_ : _ -> _ -> _ -> _ -> _ -> Prop), _ => (intro; zb_t)
     
    | |- forall _, _ =>
        first [ repkit
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepArenaBackP.trep_arena_back_ok
              | exact (proj1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst)
              | exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst)
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_zs_ok
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_zs_ok ]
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
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LawTsysS.LR_TSYS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_tsys_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BYTES_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FP_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.TREP_FP_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FRAME_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.Chk_HdNewT.TREP_FRAME_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SLOTW_T => slotw_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDNEW_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewP.HDNEW_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SREP_HAX_T => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SrepHaxP.SREP_HAX_T_inst
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS.minvc_reframe_hS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.minvc_reframe_hS_proof.minvc_reframe_hS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocE.rmalloc_stmt_e => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rfree_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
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
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt => exact asm_kill_P2
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_body => zb_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS.zalloc_siteAS_stmt => zb_t
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS.hput_siteS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.hput_siteS_proof.hput_siteS_gen
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS.P_dsl_flag_S_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_stmt.stage_siteS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_proof.stage_siteS_gen
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS.report_siteGPS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS.keep_siteOS_stmt => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS_proof.keep_siteOS_proof_body
  | _ => pd
  end end.

  Lemma arm_2_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 2%N.
  Proof using rc H_GZCLOSE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A02_proof.S_A02_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH).
    all: try kp.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
    all: try pc.
  Qed.
End ArmsP02.
