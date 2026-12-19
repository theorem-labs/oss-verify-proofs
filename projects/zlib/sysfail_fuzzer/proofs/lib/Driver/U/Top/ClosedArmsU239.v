(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Spec Ubsan.
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzRdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzBmapLaws2P GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU LibRepP GzRepsCWQ RF_mallocE
  GzCallConcU GzRocDSU GzWriteDSU GzRheapRoU GzReadFrameHU GzStrErrCalleeSU hput_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzReadLawsU GzReadLaws2U
  GzRpresLawsU A_noteGOU A_reportGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require minvc_reframe_hSU_proof keep_siteOSU_static_proof zalloc_siteA_r2_proof
  hget0_siteSU_proof dsl_flag_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf GzReadTopU GzreadCompU GzReadNrSUK_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_39 AsmPremisesU
  ClosedArmsU27 ClosedArmsU2File ClosedArmsU40Read.
Open Scope Z_scope.

Section ReadArm.
Context {rc : runConstT}.
Local Ltac read_leaf := first [
  exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU
  | exact GzCallConcU.gzc_rpres_stkU | exact GzCallConcU.gzc_rauxv_frameU
  | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU
  | exact GzReadFrameHU.gz_defrepC_heap_frame | exact GzReadFrameHU.gz_infrepC_heap_frame
  | exact LibBlkMap.bmap_In | solve [apply Z.leb_le; vm_compute; reflexivity] ].

Lemma gzread_nr_U : @AsmArmsU_39.P_39_GZRNR rc.
Proof. eapply GzReadNrSUK_proof.gzread_nr_specSUK; read_leaf. Qed.

Lemma gzread_U (read : GzReadTopU.GZ_READ_U) : @AsmArmsU_39.P_39_GZR rc.
Proof.
  eapply GzreadCompU.gzread_compU with (str_out := fun _ _ => True)
    (D_read := GzRocDSU.GZREAD_DEPTH_U) (D_gzerr := GzWriteDSU.GZERROR_DEPTH_U);
    first [ read_leaf | exact read | exact (ClosedArmsU40Read.error_U (fun _ _ => True))
          | exact GzReadRunW2Pf.gz_read_runW2C | exact GzStrErrCalleeSU.strerror_gz_spec_S_U
          | exact GzCallConcU.gzc_prelro_frameU | exact GzCallConcU.gzc_prelro_rpresU
          | exact GzCallConcU.gzc_rheap_hstoreU | exact GzCallConcU.gzc_rauxv_hstoreU
          | exact GzCallConcU.gzc_heap_apart_xsysU | exact GzCallConcU.gzc_rpres_transU
          | exact GzCallConcU.gzc_rpres_weakenU | exact GzCallConcU.gzc_rpres_xU
          | exact GzCallConcU.gzc_rpres_clientU | exact GzCallConcU.gzc_rpres_listU
          | exact GzCallConcU.gzc_tls_clientU | exact GzCallConcU.gzc_rclient_aboveU
          | exact GzCallConcU.gzc_rclient_monoU | exact GzCallConcU.gzc_bmap_keepU
          | exact GzRpresLawsU.gz_tls_belowU | exact GzRpresLawsU.gz_rheap_tls_U
          | exact GzRpresLawsU.gz_rpres_shiftU | exact GzBmapLawsInstP.rheap_nodup_U
          | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzBmapLawsInstP.lbl_named_inst
          | exact GzBmapLaws2P.bmap_inj_inst | exact GzReadLawsU.gz_prelro_bufU
          | exact GzReadLawsU.gz_rpres_shrinkU | exact GzReadLawsU.gz_errno_posU
          | exact GzRheapRoU.gzc_rheap_not_roU | exact GzReadLaws2U.gz_fresh_drop_U
          | (intros st heap m k x HR HK HX; apply (GzRheapRoU.gzc_rheap_not_roU st heap m x HR); exists k; split; assumption)
          | solve [unfold GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO; intros; exact I] ].
Qed.

Definition verify (read : GzipRead.Spec.contract GzipRead.Ubsan.image) :
    GzipReader.Spec.contract GzipReader.Ubsan.image :=
  GzipReader.Ubsan.lift (gzread_U (GzipRead.Ubsan.lower read)).
Definition reader := verify ClosedArmsU40Read.read_contract.

Lemma arm_39_of_read (read : GzipReader.Spec.contract GzipReader.Ubsan.image) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 39%N.
Proof.
  apply AsmArmsU_39.arm_39_U.
  - exact hget0_siteSU_proof.hget0_siteSU_proof.
  - exact dsl_flag_spec_r2_proof.dsl_flag_spec_r2.
  - exact A_noteGOU.note_siteGSU_proof.
  - eapply KeepGzRdS.bud_keep_rdS; lia.
  - eapply KeepGzRdS.blk_keep_rdS; lia.
  - exact (GzipReader.Ubsan.lower read).
  - exact gzread_nr_U.
  - exact A_reportGOU.report_siteGPSU_proof.
  - eapply keep_siteOSU_static_proof.keep_siteOSU_static_proof;
      first [ exact (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof LIBU HPU)
            | exact asm_vm | exact ClosedArmsU2File.arena_U | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof | exact ClosedArmsU27.slotw_U ].
  - exact ClosedArmsU27.kill_U.
  - eapply hput_siteSU_proof.hput_siteSU_gen;
      first [exact asm_frame | exact asm_vm | exact asm_hp_none | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_some_ok
            | exact (minvc_reframe_hSU_proof.minvc_reframe_hSU_proof LIBU HPU)].
  - exact ClosedArmsU27.keep_file_U.
  - exact AsmPremisesU.asm_gzok.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZEA_inst.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZSZ0_inst.
  - exact GzReadGzreadCS.gzread_run.
Qed.
Definition arm_39_U := arm_39_of_read reader.
End ReadArm.
