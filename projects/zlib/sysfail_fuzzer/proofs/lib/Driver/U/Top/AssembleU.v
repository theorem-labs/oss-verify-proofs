(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS GzStateS GzCloseRunS DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS DinvLift ErrnoNI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg StdioFiles RDriver_iface RDriver_ifaceX RF_main.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE RF_free_spec F_fwritex_stderr F_stdio_flush F_fwrite F_stdio_exit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SpineTopSU ArmStmtSU LibRepP LawTsysSU LibRepTsysU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRepsCWQ kill_stmtSU F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_bad_siteSU_proof ser_rawz_siteSU_proof ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtRepLawsU ZtTfpSU LibRepNoWin13 A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SrepHaxU HdNewTU dsl_frame_hdr_spec_r2_proof note_sitePSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_fprintf F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_S01_TK_proof SU_S02_RK_proof SU_S03_L_proof SU_S06_VOP_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_S09_EK_proof SU_S10_SREK_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_S07_U0_proof SU_S08_TD_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_V2_SUB0_proof SU_V3_SUB1_proof SU_V4_SUB14_proof SU_V3_SUB23_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_V6_SUB6_proof SU_V7_SUB7_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_S05_J_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_V_stmts SU_S11_X_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require UbsanImplS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmModelU AsmPremisesU AsmGzCloseU.
Open Scope Z_scope.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.

Section Arms.
  Hypothesis H_ARMS : forall (rc : runConstT) k, (k < 59)%N -> k <> 27%N ->
    arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU k.
  Hypothesis H_ARM27 : forall (rc : runConstT), arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 27%N.
  Section AssembleU.
    Context {rc : runConstT} {rl : runLaunchT}.

    #[local] Ltac leaf := first
      [ exact asm_frame | exact asm_frame_s | exact asm_vm | exact asm_statics | exact asm_empty | exact asm_begin
      | exact asm_blks | exact asm_kinds | exact asm_clear | exact asm_fa_ready | exact asm_bytes | exact asm_hp_none
      | exact asm_nowin13
      | exact dsl_frame_hdr_spec_r2_proof.dsl_frame_hdr_spec_r2_proof | exact note_sitePSU_proof.note_sitePSU_proof
      | exact A_noteGOU.note_siteGSU_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sysm_reset.tramp_sysm_resetSU_spec | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
      | exact AsmGzCloseU.kill_U | exact (@AsmPremisesU.asm_ser_def rc) | exact (@AsmPremisesU.asm_ser_inf rc) | exact (@AsmPremisesU.asm_ser_gz rc) | exact (@AsmPremisesU.asm_ser_fd rc)
      | exact (proj1 (ser_rawz_siteSU_proof.ser_rawz_siteSU_gen LIBU HPU asm_frame asm_vm asm_bytes))
      | exact (proj2 (ser_rawz_siteSU_proof.ser_rawz_siteSU_gen LIBU HPU asm_frame asm_vm asm_bytes))
      | exact (ser_bad_siteSU_proof.ser_bad_siteSU_gen LIBU HPU asm_frame asm_vm)
      | (split; [lia | vm_compute; congruence]) ].

    Lemma asm_FL0 : SU_S03_L.frag_L0_stmtSU LIBU HPU.
    Proof. eapply SU_S03_L_proof.frag_L0_proofSU; leaf. Qed.
    Lemma asm_FL0x : SU_S03_L.frag_L0x_stmtSU LIBU HPU.
    Proof. eapply SU_S03_L_proof.frag_L0x_proofSU; leaf. Qed.
    Lemma asm_FJ : SU_S05_J.frag_J_stmtSU LIBU HPU.
    Proof. eapply SU_S05_J_proof.frag_J_proofSU; leaf. Qed.
    Lemma asm_HSNAP : SU_V_stmts.V_snap_stmtSU ZS KD KI KG SD SI SG SF LIBU HPU.
    Proof. eapply SU_V2_SUB0_proof.SU_V2_SUB0_proof; leaf. Qed.
    Lemma asm_HCHK : forall sub, 1 <= sub <= 7 -> SU_V_stmts.V_check_stmtSU ZS KD KI KG SD SI SG SF LIBU HPU sub.
    Proof.
      intros sub Hs. assert (E : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
      destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]].
      - eapply SU_V3_SUB1_proof.V_digest_proofSU; leaf.
      - eapply SU_V4_SUB14_proof.V_count_proofSU; leaf.
      - eapply SU_V3_SUB23_proof.V_last_proofSU; leaf.
      - eapply SU_V3_SUB23_proof.V_live_proofSU; leaf.
      - eapply SU_V4_SUB14_proof.V_slot_proofSU; leaf.
      - eapply SU_V6_SUB6_proof.SU_V6_SUB6_proof; leaf.
      - eapply SU_V7_SUB7_proof.V_alloc_proofSU; leaf.
    Qed.
    Lemma asm_FVOP : SU_S06_VOP.frag_VOP_stmtSU ZS KD KI KG SD SI SG SF LIBU HPU.
    Proof. eapply SU_S06_VOP_proof.frag_VOP_proofSU; first [leaf | exact asm_HCHK | exact asm_HSNAP]. Qed.
    Lemma asm_FU0 : SU_S07_U0.frag_U0_stmtSU ZS KD KI KG SD SI SG SF LIBU HPU.
    Proof. eapply SU_S07_U0_proof.SU_S07_U0_proof; leaf. Qed.
    Lemma asm_FTD1 : SU_S08_TD.frag_TD1_body_stmtSU KD KI KG LIBU HPU.
    Proof. eapply SU_S08_TD_proof.frag_TD1_body_proofSU; leaf. Qed.
    Lemma asm_FTD2 : SU_S08_TD.frag_TD2_body_stmtSU KD KI KG LIBU HPU.
    Proof. eapply SU_S08_TD_proof.frag_TD2_body_proofSU; leaf. Qed.
    Lemma asm_FE0a : SU_S09_EK.frag_E0a_keep_stmtSU LIBU HPU.
    Proof. eapply SU_S09_EK_proof.frag_E0a_keep_proofSU; leaf. Qed.
    Lemma asm_FE0 : SU_S09_EK.frag_E0_keep_stmtSU HPU.
    Proof. eapply SU_S09_EK_proof.frag_E0_keep_proofSU; leaf. Qed.
    Lemma asm_FRR : SU_S02_RK.frag_R_keep_stmtSU ZS KD KI KG SD SI SG SF HPU.
    Proof. eapply SU_S02_RK_proof.frag_R_keep_proofSU; leaf. Qed.

     
    Theorem target_run_U : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_ifaceX.ptarget_run_stmtx rc RUNU.
    Proof.
      exact (@SpineTopSU.target_run_topSU rc ZS KD KI KG SD SI SG SF DR IR RH WH LIBU HPU
               asm_FL0 asm_FJ asm_FVOP asm_FL0x asm_FU0
               SU_S08_TD_proof.frag_TD_head_proofSU SU_S08_TD_proof.frag_TD_ohead_proofSU asm_FTD1
               SU_S08_TD_proof.frag_TD_itail_proofSU SU_S08_TD_proof.frag_TD_otail_proofSU asm_FTD2
               SU_S08_TD_proof.frag_TD2_tail_proofSU
               asm_FE0a asm_FE0 (SU_S10_SREK_proof.frag_S0_keep_proofSU ZS KD KI KG SD SI SG SF HPU)
               asm_statics asm_empty asm_hp_none asm_begin asm_FRR (SU_S10_SREK_proof.frag_RE_keep_proofSU HPU)
               SU_S11_X_proof.SU_S11_X_proof (SU_S01_TK_proof.frag_T_keep_proofSU ZS KD KI KG SD SI SG SF)
               AsmPremisesU.asm_eni asm_frame asm_vm AsmModelU.asm_dkeep AsmModelU.asm_skeep asm_blks asm_kinds AsmPremisesU.asm_gzok
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZWQ_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZUI_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZWB_inst
               A_noteGOU.note_siteGSU_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof (H_ARMS rc) (H_ARM27 rc)).
    Qed.

     
    Theorem plain_main_proof_U : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.pmain_stmt rc rl RUNU.
    Proof.
      exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_main.plain_main_proof rc rl OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_fprintf.fprintf_diag_proof_r2 PState) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_fwritex_stderr.fwritex_stderr_proof
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_stdio_flush.stdio_write_flush_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_fwrite.fwrite_diag_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
               RUNU target_run_U).
    Qed.
  End AssembleU.

   
  Theorem ubsan_impl_U : ZTopDsl.ubsanD_impl_stmt ZS KD KI KG SD SI SG SF.
  Proof.
    exact (UbsanImplS.ubsan_impl_from_mainU ZS KD KI KG SD SI SG SF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_stdio_exit.stdio_exit_proof_ps
             (fun rc rl => @plain_main_proof_U rc rl)).
  Qed.

End Arms.
