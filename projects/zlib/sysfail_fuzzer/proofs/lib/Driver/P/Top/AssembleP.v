(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS GzStateS DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS DinvLift ErrnoNI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg StdioFiles RDriver_iface RDriver_ifaceX RF_main AddrPS SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE RF_free_spec F_fwritex_stderr F_stdio_flush F_fwrite F_stdio_exit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SpineTopS ArmStmtS LibRepP GzRepsC GzRepsCWQ GzCloseHinvP kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_reset F_tramp_sysm_fd_info RF_malloc_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ser_def_siteS_proof ser_inf_siteS_proof ser_gz_siteS_proof
  ser_fd_siteS_proof ser_rawz_siteS_proof ser_bad_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP ZdLibDP ZdLib3DPok ZdParamsP ZdPblSmallP ZdCopyClosedP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP ZiMarkPE ZiInit2PB ZiApiP ZiGetDictP ZiMarkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS LibRepNoWin13 LR_FD_RANGE_P A_noteGO ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU ZdRdiSdU ZdRdiStmtU ZdRdiPostU ZdDeqCopy14U ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_sitePS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_fprintf F_vfprintf GzqLeafPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_S01_TK_proof S_S02_RK_proof S_S09_EK_proof S_S10_SREK_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_S06_VOP_proof S_S08_TD_proof S_S08_TD_proof2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_V2_SUB0_proof S_V3_SUB1_proof S_V3_SUB23_proof S_V4_SUB14_proof
  S_V6_SUB6_proof S_V7_SUB7_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S03_L_proof S_S05_J_proof S_S07_U0_proof S_S11_X_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require PlainImplS HaltsAnyMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferLawsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkInstD ZArmsFactsS44_58 ErrnoNIP ZArmsInstHiS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerErrnoS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRun GzSetparamsRunPf GzWritePf GzCompRunPf GzPrintfRunPf
  GzReadRunPf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadCS GzRdDinvRunS GzGetsRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec ZArmsAMS ZArmsAM0S Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmArmsAllP.
Open Scope Z_scope.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.

 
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

 
#[local] Ltac leafkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sysm_reset.tramp_sysm_reset_spec
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sysm_fd_info.tramp_sysm_fd_info_spec
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_sitePS_proof.note_sitePS_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzeof_stmtPS_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gztell_stmtPS_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_zs_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_zs_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.srep_def_rdi_P
  | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLibDP.zd_libDP_ok _)
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiMarkPE.mark_P_e
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdParamsP.gsn_okP
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_small0_P
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_smallG_P
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.rdi_params_switch14
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdU.rdi_setdict
  | exact (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiPostU.rdi_sethdr
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
            (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib3DPok.zd_lib3DP_ok
  | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.mkZiLibDP;
     [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInit2PB.init2_P_ok
     | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiApiP.prime_P
     | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiGetDictP.getdict_P
     | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiMarkP.mark_P ])
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_def_siteS_proof.ser_def_siteS_gen
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_inf_siteS_proof.ser_inf_siteS_gen
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_gz_siteS_proof.ser_gz_siteS_gen
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_fd_siteS_proof.ser_fd_siteS_gen
  | (eapply proj1; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_rawz_siteS_proof.ser_rawz_siteS_gen)
  | (eapply proj2; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_rawz_siteS_proof.ser_rawz_siteS_gen)
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ser_bad_siteS_proof.ser_bad_siteS_gen ].

 
#[local] Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.

 
#[local] Ltac headlaw := lazymatch goal with |- ?G =>
  let h := hd G in
  lazymatch h with
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FRAME_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_VM_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_CLEAR_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_clear_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_EMPTY_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_empty_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_STATICS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_statics_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_FA_READY_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_fa_ready_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BEGIN_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_begin_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_KINDS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_HP_NONE_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.LR_BLKS_lawS => law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_sitePS.note_sitePS_stmt => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.note_sitePS_proof.note_sitePS_proof
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocE.rmalloc_stmt_e => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmtS.tramp_sysm_reset_stmtS => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sysm_reset.tramp_sysm_reset_spec
  | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_V_stmts.V_snap_stmtS => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V2_SUB0_proof.S_V2_SUB0_proof
  end end.

 
#[local] Ltac vchk :=
  let sub := fresh "sub" in let Hs := fresh "Hsub" in let Hc := fresh "Hc" in
  intros sub Hs;
  assert (sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) as Hc by lia;
  destruct Hc as [->|[->|[->|[->|[->|[->| ->]]]]]];
  [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V3_SUB1_proof.V_digest_proofS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V4_SUB14_proof.V_count_proofS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V3_SUB23_proof.V_last_proofS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V3_SUB23_proof.V_live_proofS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V4_SUB14_proof.V_slot_proofS
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V6_SUB6_proof.S_V6_SUB6_proof
      with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH)
  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V7_SUB7_proof.V_alloc_proofS ].



#[local] Ltac headkit := lazymatch goal with
  | |- forall _, _ => vchk
  | |- _ => headlaw
  end.

 
Lemma asm_r_setparams : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRun.gzsetparams_run_stmt.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRunPf.gzsetparams_run
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs).
Qed.



Definition asm_skeep :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.SKEEP_at
    asm_r_setparams
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gzwrite_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_fwrite_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_putc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_puts_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_L
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.gz_look_runB
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf
    SCP SD SI SG SF.

 
Definition asm_dkeep :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInstHiS.dkeep_S
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
    SCP SD SI SG SF.

 
Definition asm_am_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.arm_model ZS KD KI KG
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAMS.AM_S
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAM0S.ZDUMMYS SCP
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAM0S.AM0S
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsAllP.asm_armPS_all
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsAllP.asm_armLS_all.

 
Definition asm_mok_P : ZTopDsl.model_okD_stmt ZS KD KI KG SD SI SG SF
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_init_pc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_phdrs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.PREAD_STAGE :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ModelOKD.model_okD_P ZS KD KI KG SD SI SG SF
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS asm_am_P
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW_at
       asm_r_setparams
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gzwrite_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_fwrite_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_putc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_puts_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_L
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.gz_look_runB
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf
       SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.PS_OF_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_def_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_inf_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_gz_at
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE_at SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.KRUN27_at.

Section DraftInputs.
   
  Hypothesis H_ARMS : forall (rc : runConstT) k, (k < 59)%N -> k <> 27%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP k.
  Hypothesis H_ARM27 : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 27%N.
  Hypothesis H_KILL : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.

  Section AssembleP.
    Context {rc : runConstT} {rl : runLaunchT}.

    #[local] Ltac inputs := exact (H_KILL rc).
    #[local] Ltac fin := repeat (first [ headkit | inputs | leafkit | lawkit | repkit | vchk
                                       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_V2_SUB0_proof.S_V2_SUB0_proof ]).

     
    Theorem target_run_P : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_ifaceX.ptarget_run_stmtx rc RUNP.
    Proof.
      refine (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SpineTopS.target_run_topS rc ZS KD KI KG SD SI SG SF DR IR RH WH
                LIBP HPP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIP.runD_zlibS_errno_ni SCP SD SI SG SF
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerErrnoS.zser_defS_errno
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerErrnoS.zser_infS_errno
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerErrnoS.ser_gzS_errno
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerErrnoS.ser_fdS_errno)
                _ _ asm_dkeep asm_skeep _ _
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseHinvP.GZ_HINV_CLOSEOK_C
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWQ_inst
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZUI_inst
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsCWQ.GZWB_inst
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
                (H_ARMS rc) (H_ARM27 rc));
      [> eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S03_L_proof.frag_L0_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S05_J_proof.frag_J_proof
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S06_VOP_proof.S_S06_VOP_proof
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S03_L_proof.frag_L0x_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S07_U0_proof.frag_U0_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof.frag_TD_head_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof.frag_TD_ohead_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof.frag_TD1_body_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof2.frag_TD_itail_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof2.frag_TD_otail_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof2.frag_TD2_body_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S08_TD_proof2.frag_TD2_tail_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S09_EK_proof.frag_E0a_keep_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S09_EK_proof.frag_E0_keep_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S10_SREK_proof.frag_S0_keep_proofS
       | idtac | idtac | idtac | idtac
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S02_RK_proof.frag_R_keep_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S10_SREK_proof.frag_RE_keep_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S11_X_proof.frag_X_proofS
       | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_S01_TK_proof.frag_T_keep_proofS
       | idtac | idtac | idtac | idtac ].
      all: fin.
    Qed.

     
    Definition main_from_P1_P :=
      @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_main.main_from_P1 rc rl
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_fprintf.fprintf_diag_proof_r2 PState)
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_fwritex_stderr.fwritex_stderr_proof
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_stdio_flush.stdio_write_flush_proof
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_fwrite.fwrite_diag_proof
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof RUNP target_run_P.

     
    Theorem plain_main_proof_P : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.pmain_stmt rc rl RUNP.
    Proof.
      exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_main.plain_main_proof rc rl
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_fprintf.fprintf_diag_proof_r2 PState)
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_fwritex_stderr.fwritex_stderr_proof
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_stdio_flush.stdio_write_flush_proof
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_fwrite.fwrite_diag_proof
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
               RUNP target_run_P).
    Qed.
  End AssembleP.

   
  Theorem plain_impl_P : ZTopDsl.plainD_impl_stmt ZS KD KI KG SD SI SG SF.
  Proof.
    exact (PlainImplS.plain_impl_from_mainS ZS KD KI KG SD SI SG SF
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_stdio_exit.stdio_exit_proof_ps
             (fun rc rl => @plain_main_proof_P rc rl)).
  Qed.

   
  Theorem plain_halts_P :
      halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
        (mkImage OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_init_pc
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_phdrs).
  Proof.
    exact (HaltsAnyMain.plain_halts_any_exit_lps_of_main ZS KD KI KG SD SI SG SF
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_stdio_exit.stdio_exit_proof_ps
             (fun rc rl => @plain_main_proof_P rc rl) asm_mok_P).
  Qed.
End DraftInputs.
