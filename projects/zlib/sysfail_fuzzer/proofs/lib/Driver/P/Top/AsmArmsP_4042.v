(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC GzRepsCWQ GzCloseHinvP GzCloseS GzStateP
  GzRdOpsP GzCallConcP GzReadP GzRdRunWC DPSImg AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS flag_siteS_proof
  GzRocDS GzWriteDS GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS A_noteGO PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS_proof report_siteGPS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf GzqLeafPf S_A40_proof S_A41_proof S_A42_proof
  GzGetcWRKP GzGetcNrPK_proof GzUngetcNrPK_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadFrameP GzRepsCRH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzReadM GzReadRun GzEAKeepLoad GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS KeepGzRdS.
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

 
#[local] Ltac lawd := lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS _ _ _ _ _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NZ_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_SOME_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_ZTINV_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_REFILE_GZ_lawS _ _ _ _ _ => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
  end.

 
Lemma asm_d40_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZFREAD_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d41_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d41_read : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P + 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d41_err : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P + 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d42_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZUNGETC_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d42_32 : 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZUNGETC_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.

Section ArmsP.
  Context {rc : runConstT}.

   
   
  Hypothesis H_GZFR : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzfread_stmtWRK rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzfread OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZFREAD_DEPTH_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
   
  Hypothesis H_GZRF : forall m L p g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadP.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS DR IR m L p g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRun.gz_rdW g -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.COPY -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_avail_in g = 0) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.LOOK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_again g = 0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzEAKeepLoad.gz_ea g -> RH m L p g.
   
  Hypothesis H_GZREAD : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadPW2.gz_read_stmtPW2 rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap DR IR
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gz_read OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZREAD_DEPTH_P.
   
  Hypothesis H_GZU : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdOpsP.gzungetc_stmtWRK rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzungetc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZUNGETC_DEPTH_P.

   
  Lemma arm_40_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 40%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A40_proof.S_A40_proof rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBP HPP) with (GZFREAD_DEPTH_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZFREAD_DEPTH_P).
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - reflexivity.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.flag_siteS_proof.P_dsl_flag_S.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzeof_stmtPS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_siteGPS_proof.report_siteGPS_proof.
    - exact asm_d40_le.
    - exact H_GZFR.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZEA_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZSZ0_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWQ_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZUI_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWB_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCRH.GZRH_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZCP0_inst.
    - exact H_GZRF.
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.bud_keep_rdS; lia).
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.blk_keep_rdS; lia).
  Qed.

   
  Lemma arm_41_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 41%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A41_proof.S_A41_proof rc ZS KD KI KG SD SI SG SF LIBP HPP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P).
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - reflexivity.
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.bud_keep_rdS; lia).
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.blk_keep_rdS; lia).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    - exact asm_d41_le.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzGetcWRKP.gzgetc_WRK_C OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P asm_d41_read asm_d41_err H_GZREAD).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzGetcNrPK_proof.gzgetc_nr_specPK_C OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZGETC_DEPTH_P).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRdRunWC.gzgetc_runK.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZEA_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWQ_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZUI_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCRH.GZRH_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWB_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZCP0_inst.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZSZ0_inst.
  Qed.

   
  Lemma arm_42_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 42%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A42_proof.S_A42_proof rc ZS KD KI KG SD SI SG SF LIBP HPP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZUNGETC_DEPTH_P).
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - lawd.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof.
    - reflexivity.
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.bud_keep_rdS; lia).
    - (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzRdS.blk_keep_rdS; lia).
    - exact asm_d42_le.
    - exact H_GZU.
    - (eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzUngetcNrPK_proof.gzungetc_nr_specPK rc); first [ exact asm_d42_32 | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame ]).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C.
  Qed.

End ArmsP.
