(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzGrantInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzReadFrameHU GzRheapRoU GzRocDSU GzWriteDSU GzReadSUW
  PrelroKitSU GzRepsC RF_mallocE RF_freeE ArmStmtSU SUSpFrame RMalloc_iface
  GzCstoreU F_tramp_sys_read F_strerror GzDcTU GzDcTCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2_proof SnprintfDynSUL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU USpPres USpPresNC
  GzRclientSplitU GZ_ERRNO_NONNULL_lawSU ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require GzIinit2U GzIresetNU ZiInit2ZcU ZiInflZcUEQ ZiInflZcUEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorSpecDSU GzReadLoopInvU GzReadTopU GzReadCloseU GzSkipPfFinU
  GzFreadWRKU GzGetcWRKU GzUngetcWRKU gzgets_sitePSU_top
  GzLoadPfU GzLoadB2PfU GzLoadXhPfU GzAvailPfU GzFetchPfU GzLookConcU
  GzMallocCalleeSU GzFreeCalleeSU GzMemcpyNBU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_40 AsmArmsU_41 AsmArmsU_42 AsmArmsU_43 ClosedArmsU40.
Open Scope Z_scope.

Section Read.
Context {rc : runConstT}.
Local Ltac depth := repeat split; apply Z.leb_le; vm_compute; reflexivity.

Lemma error_U (strings : Z -> Z -> Prop) : GzReadLoopInvU.GZERR_HYP_U strings.
Proof.
  apply (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
    SnprintfDynSUL_proof.snprintf_dyn_proofSUL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e).
  apply Z.leb_le; vm_compute; reflexivity.
Qed.

Ltac read_law :=
  first [ assumption | exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU
  | exact GzCallConcU.gzc_rpres_stkU | exact GzCallConcU.gzc_rauxv_frameU
  | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU
  | exact GzCallConcU.gzc_prelro_frameU | exact GzCallConcU.gzc_rheap_hstoreU
  | exact GzCallConcU.gzc_rpres_xU | exact GzCallConcU.gzc_rauxv_hstoreU
  | exact GzCallConcU.gzc_heap_apart_xsysU | exact GzCallConcU.gzc_rpres_transU
  | exact GzCallConcU.gzc_rpres_weakenU | exact GzCallConcU.gzc_rheap_disjU
  | exact GzCallConcU.gzc_prelro_rpresU | exact GzCallConcU.gzc_rpres_clientU
  | exact GzCallConcU.gzc_rpres_listU | exact GzCallConcU.gzc_tls_clientU
  | exact GzCallConcU.gzc_rclient_aboveU | exact GzCallConcU.gzc_bmap_keepU
  | exact GzCallConcU.gzc_rauxv_tsysU | exact GzCallConcU.gzc_rheap_tsysU
  | exact GzCallConcU.gzc_sched_apart_tsysU | exact GzCallConcU.gzc_sched_dstateU
  | exact GzCallConcU.gzc_tsys_belowU | exact GzCallConcU.gzc_rheap_posU
  | exact GzCallConcU.gzc_rclient_monoU | exact GzCallConcU.gzc_prelro_hstoreU
  | exact GzReadFrameHU.gz_defrepC_heap_frame | exact GzReadFrameHU.gz_infrepC_heap_frame
  | exact LibBlkMap.bmap_In | exact GzRpresLawsU.gz_tls_belowU | exact GzRpresLawsU.gz_rheap_tls_U
  | exact GzRpresLawsU.gz_rpres_shiftU | exact USpPres.rpres_refl | exact PrelroKitSU.gzc_prelro_above
  | exact USpPresNC.gz_rpres_nonclientU | exact USpPresNC.gz_rclient_heapU
  | exact GzBmapLawsInstP.rheap_nodup_U | exact GzBmapLawsInstP.bmap_lookup_inst
  | exact GzBmapLawsInstP.lbl_named_inst | exact GzGrantInst.gz_grant_unkeptU
  | exact GzRheapRoU.gzc_rheap_not_roU | exact GzReadRunW2Pf.gz_read_runW2C
  | exact GzCstoreU.gz_rheap_cstoreU | exact GzCstoreU.gz_rauxv_cstoreU | exact GzCstoreU.gz_rclient_blkU
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_read.tramp_sys_readSU_spec | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_strerror.strerrorSU_spec
  | exact GZ_ERRNO_NONNULL_lawSU.gz_errno_nonnull_U | exact GzRclientSplitU.gz_rclient_splitU
  | (intros st LB m k x HR HK HX; apply (GzRheapRoU.gzc_rheap_not_roU st LB m x HR); exists k; split; assumption)
  | exact GzCallConcU.gzc_prelro_tsysU
  | exact (error_U (fun _ _ => True)) | solve [intros; exact I] | solve [depth] ].

Lemma skip_U (fetch : GzReadLoopInvU.FETCH_HYP_U) : GzReadLoopInvU.SKIP_HYP_U.
Proof.
  eapply GzSkipPfFinU.gz_skip_walkSUW2 with (GZFETCH_DEPTH_SU := GzRocDSU.GZFETCH_DEPTH_U);
    read_law.
Qed.

Definition read_U (fetch : GzReadLoopInvU.FETCH_HYP_U) (decomp : GzReadLoopInvU.DECU_HYP_U)
    (load : GzReadLoopInvU.LOADK_HYP_U) : GzReadTopU.GZ_READ_U :=
  GzReadCloseU.gz_read_UC (error_U GzReadLoopInvU.ROSTR) fetch decomp (skip_U fetch) load.

Lemma fread_U (read : GzReadTopU.GZ_READ_U) : AsmArmsU_40.P_40_GZFR.
Proof.
  eapply GzFreadWRKU.gzfread_WRKU with (str_out := fun _ _ => True)
    (GZREAD_DEPTH_SU := GzRocDSU.GZREAD_DEPTH_U) (GZERROR_DEPTH_SU := GzWriteDSU.GZERROR_DEPTH_U);
    read_law.
Qed.

Lemma getc_U (read : GzReadTopU.GZ_READ_U) : AsmArmsU_41.P_41_GZG.
Proof.
  eapply GzGetcWRKU.gzgetc_W2_U with (str_out := fun _ _ => True)
    (rclientS := GzCallConcU.gzc_rclientU) (GZREAD_DEPTH_SU := GzRocDSU.GZREAD_DEPTH_U)
    (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law.
Qed.

Definition look_U_stmt : Prop :=
  @GzReadSUW.gz_look_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
    GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    GzRocDSU.GZLOOK_DEPTH_U.

Lemma ungetc_U (look : look_U_stmt) (fetch : GzReadLoopInvU.FETCH_HYP_U) : AsmArmsU_42.P_42_GZU.
Proof.
  pose proof (skip_U fetch) as skip.
  eapply GzUngetcWRKU.gzungetc_W2_U with (str_out := fun _ _ => True)
    (rclientS := GzCallConcU.gzc_rclientU) (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
    (GZSKIP_DEPTH_SU := GzRocDSU.GZSKIP_DEPTH_U) (GZLOOK_DEPTH_SU := GzRocDSU.GZLOOK_DEPTH_U);
    read_law.
Qed.

Lemma gets_U (fetch : GzReadLoopInvU.FETCH_HYP_U) : AsmArmsU_43.P_43_GZGETS.
Proof.
  exact (gzgets_sitePSU_top.gzgets_sitePSU_proof_given
    GzRocDSU.GZFETCH_DEPTH_U fetch ltac:(depth)
    GzRocDSU.GZSKIP_DEPTH_U (skip_U fetch) ltac:(depth)
    GzWriteDSU.GZERROR_DEPTH_U (fun F LA => error_U (GzCallConcU.gzc_str_outU F LA)) ltac:(depth)).
Qed.

Lemma load_U : GzReadLoopInvU.LOADK_HYP_U.
Proof.
  eapply GzLoadB2PfU.gz_load_B2K_proofSU with
    (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law.
Qed.

#[local] Abbreviation read_at op d := (op GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
  GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
  GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC d).

Lemma avail_U : read_at (@GzReadSUW.gz_avail_stmtSUW2 rc) GzRocDSU.GZAVAIL_DEPTH_U.
Proof.
  eapply GzAvailPfU.gz_avail_walkSUW2 with (GZLOAD_DEPTH_SU := GzRocDSU.GZLOAD_DEPTH_U).
  all: lazymatch goal with
  | |- context [GzReadSUW.gz_load_in_B2K_stmtSU] => eapply GzLoadPfU.gz_load_in_B2K_proofSU with
                (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law
  | |- _ => read_law end.
Qed.

Lemma decomp_user_U : GzReadLoopInvU.DECU_HYP_U.
Proof.
  eapply GzDcTU.gz_decomp_user_topU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
      (GZAVAIL_DEPTH_S := GzRocDSU.GZAVAIL_DEPTH_U);
    first [exact avail_U | exact ZiInflZcUEQW.dinf0_zcUEQW | read_law].
Qed.

Lemma decomp_out_U : read_at (@GzReadSUW.gz_decomp_out_stmtSUW2 rc) GzRocDSU.GZDECOMP_DEPTH_U.
Proof.
  eapply GzDcTCU.gz_decomp_out_topU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
      (GZAVAIL_DEPTH_S := GzRocDSU.GZAVAIL_DEPTH_U);
    first [exact avail_U | exact ZiInflZcUEQ.dinf0_zcUEQ | read_law].
Qed.

 
Local Definition fmt_ctx : ArmStmtSU.actxSU :=
  ArmStmtSU.ACTXSU 0 0 (((0%N, 0), 0), 0, 0) nil 0 0 0 0 (SUSpFrame.SUCONST 0 0 0 0 0 0).

Lemma look_U : look_U_stmt.
Proof.
  eapply GzLookConcU.gz_look_walkSU_c with (F := fmt_ctx) (LA := nil)
    (GZAVAIL_DEPTH_SU := GzRocDSU.GZAVAIL_DEPTH_U) (D_gzerr := GzWriteDSU.GZERROR_DEPTH_U)
    (TMALLOC_STACK_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RMALLOC_STACK) (FREE_STACK_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK)
    (IINIT2_STACK_S := ZiStmtDU.ZI_STACK_U) (IINIT2_TICKS_S := 1)
    (IRESET_STACK_S := ZiStmtDU.ZI_STACK_U) (MEMCPY_STACK_S := 0).
  all: first [ exact GzMallocCalleeSU.malloc_spec_zSU | exact GzFreeCalleeSU.free_spec_zSU
             | exact avail_U | exact (error_U (GzCallConcU.gzc_str_outU fmt_ctx nil))
             | solve [eapply GzIinit2U.iinit2_gz_spec_zSU; first [exact ZiInit2ZcU.init2_zcU_ok | depth]]
             | solve [eapply GzIresetNU.ireset_gz_spec_zSU_N; depth]
             | solve [eapply GzMemcpyNBU.memcpy_gz_spec_S_stmtNB_U; read_law] | depth ].
Qed.

Lemma fetch_U : GzReadLoopInvU.FETCH_HYP_U.
Proof.
  eapply GzFetchPfU.gz_fetch_walkSUW2 with (GZLOOK_DEPTH_SU := GzRocDSU.GZLOOK_DEPTH_U)
    (GZDECOMP_DEPTH_SU := GzRocDSU.GZDECOMP_DEPTH_U) (GZLOAD_DEPTH_SU := GzRocDSU.GZLOAD_DEPTH_U).
  all: lazymatch goal with
  | |- context [GzReadSUW.gz_look_stmtSUW2] => exact look_U
  | |- context [GzReadSUW.gz_decomp_out_stmtSUW2] => exact decomp_out_U
  | |- context [GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU] => eapply GzLoadXhPfU.gz_load_xhave_KH_proofSU with
                    (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law
  | |- _ => read_law end.
Qed.

Definition arm_40_U := ClosedArmsU40.arm_40_U (fread_U (read_U fetch_U decomp_user_U load_U)).
Definition arm_41_U := ClosedArmsU40.arm_41_U (getc_U (read_U fetch_U decomp_user_U load_U)).
Definition arm_42_U := ClosedArmsU40.arm_42_U (ungetc_U look_U fetch_U).
Definition arm_43_U := ClosedArmsU40.arm_43_U (gets_U fetch_U).
End Read.
