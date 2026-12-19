(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipLoad Require Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDecompress Require Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require SkipUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec Ubsan.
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

Lemma skip_machine (source : GzipStage.Ubsan.fetch) : GzReadLoopInvU.SKIP_HYP_U.
Proof.
  pose proof (GzipStage.Ubsan.lower_fetch source) as fetch.
  eapply GzSkipPfFinU.gz_skip_walkSUW2 with (GZFETCH_DEPTH_SU := GzRocDSU.GZFETCH_DEPTH_U);
    read_law.
Qed.

Definition skip_contract source := SkipUbsan.lift (skip_machine source).
Definition skip_U source := SkipUbsan.lower (skip_contract source).

Definition read_U (source : GzipStage.Ubsan.fetch) (decomp : GzReadLoopInvU.DECU_HYP_U)
    (load : GzReadLoopInvU.LOADK_HYP_U) : GzReadTopU.GZ_READ_U :=
  GzReadCloseU.gz_read_UC (error_U GzReadLoopInvU.ROSTR) (GzipStage.Ubsan.lower_fetch source) decomp (skip_U source) load.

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

Lemma ungetc_U (look : look_U_stmt) (source : GzipStage.Ubsan.fetch) : AsmArmsU_42.P_42_GZU.
Proof.
  pose proof (GzipStage.Ubsan.lower_fetch source) as fetch.
  pose proof (skip_U source) as skip.
  eapply GzUngetcWRKU.gzungetc_W2_U with (str_out := fun _ _ => True)
    (rclientS := GzCallConcU.gzc_rclientU) (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
    (GZSKIP_DEPTH_SU := GzRocDSU.GZSKIP_DEPTH_U) (GZLOOK_DEPTH_SU := GzRocDSU.GZLOOK_DEPTH_U);
    read_law.
Qed.

Lemma gets_U (source : GzipStage.Ubsan.fetch) : AsmArmsU_43.P_43_GZGETS.
Proof.
  exact (gzgets_sitePSU_top.gzgets_sitePSU_proof_given
    GzRocDSU.GZFETCH_DEPTH_U (GzipStage.Ubsan.lower_fetch source) ltac:(depth)
    GzRocDSU.GZSKIP_DEPTH_U (skip_U source) ltac:(depth)
    GzWriteDSU.GZERROR_DEPTH_U (fun F LA => error_U (GzCallConcU.gzc_str_outU F LA)) ltac:(depth)).
Qed.

Lemma direct_machine : GzReadLoopInvU.LOADK_HYP_U.
Proof.
  eapply GzLoadB2PfU.gz_load_B2K_proofSU with
    (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law.
Qed.

Definition direct_contract := GzipLoad.Ubsan.lift_direct direct_machine.
Definition load_U := GzipLoad.Ubsan.lower_direct direct_contract.

Lemma input_machine : GzipLoad.Ubsan.input.
Proof.
  eapply GzLoadPfU.gz_load_in_B2K_proofSU with
    (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law.
Qed.

Lemma output_machine : GzipLoad.Ubsan.output.
Proof.
  eapply GzLoadXhPfU.gz_load_xhave_KH_proofSU with
    (str_out := fun _ _ => True) (GZERROR_STACK_SU := GzWriteDSU.GZERROR_DEPTH_U); read_law.
Qed.

Definition input_contract := GzipLoad.Ubsan.lift_input input_machine.
Definition output_contract := GzipLoad.Ubsan.lift_output output_machine.

#[local] Abbreviation read_at op d := (op GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
  GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
  GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC d).

Lemma avail_U_machine : GzipStage.Ubsan.native GzipStage.Spec.Refill.
Proof.
  eapply GzAvailPfU.gz_avail_walkSUW2 with (GZLOAD_DEPTH_SU := GzRocDSU.GZLOAD_DEPTH_U).
  all: lazymatch goal with
  | |- context [GzReadSUW.gz_load_in_B2K_stmtSU] => exact (GzipLoad.Ubsan.lower_input input_contract)
  | |- _ => read_law end.
Qed.

Definition avail_U_contract := GzipStage.Ubsan.lift GzipStage.Spec.Refill avail_U_machine.
Definition avail_U := GzipStage.Ubsan.lower GzipStage.Spec.Refill avail_U_contract.

Lemma decomp_user_U_machine : GzReadLoopInvU.DECU_HYP_U.
Proof.
  eapply GzDcTU.gz_decomp_user_topU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
      (GZAVAIL_DEPTH_S := GzRocDSU.GZAVAIL_DEPTH_U);
    first [exact avail_U | exact ZiInflZcUEQW.dinf0_zcUEQW | read_law].
Qed.

Definition decomp_user_U_contract := GzipDecompress.Ubsan.lift_caller decomp_user_U_machine.
Definition decomp_user_U := GzipDecompress.Ubsan.lower_caller decomp_user_U_contract.

Lemma decomp_out_U_machine : read_at (@GzReadSUW.gz_decomp_out_stmtSUW2 rc) GzRocDSU.GZDECOMP_DEPTH_U.
Proof.
  eapply GzDcTCU.gz_decomp_out_topU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
      (GZAVAIL_DEPTH_S := GzRocDSU.GZAVAIL_DEPTH_U);
    first [exact avail_U | exact ZiInflZcUEQ.dinf0_zcUEQ | read_law].
Qed.

Definition decomp_out_U_contract := GzipDecompress.Ubsan.lift_buffer decomp_out_U_machine.
Definition decomp_out_U := GzipDecompress.Ubsan.lower_buffer decomp_out_U_contract.

 
Local Definition fmt_ctx : ArmStmtSU.actxSU :=
  ArmStmtSU.ACTXSU 0 0 (((0%N, 0), 0), 0, 0) nil 0 0 0 0 (SUSpFrame.SUCONST 0 0 0 0 0 0).

Lemma look_U_machine : GzipStage.Ubsan.native GzipStage.Spec.Inspect.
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

Definition look_U_contract := GzipStage.Ubsan.lift GzipStage.Spec.Inspect look_U_machine.
Definition look_U := GzipStage.Ubsan.lower GzipStage.Spec.Inspect look_U_contract.

Lemma fetch_machine (look : GzipStage.Ubsan.stages GzipStage.Spec.Inspect) :
  GzipStage.Ubsan.machine_fetch.
Proof.
  eapply GzFetchPfU.gz_fetch_walkSUW2 with (GZLOOK_DEPTH_SU := GzRocDSU.GZLOOK_DEPTH_U)
    (GZDECOMP_DEPTH_SU := GzRocDSU.GZDECOMP_DEPTH_U) (GZLOAD_DEPTH_SU := GzRocDSU.GZLOAD_DEPTH_U).
  all: lazymatch goal with
  | |- context [GzReadSUW.gz_look_stmtSUW2] => exact (GzipStage.Ubsan.lower GzipStage.Spec.Inspect look)
  | |- context [GzReadSUW.gz_decomp_out_stmtSUW2] => exact decomp_out_U
  | |- context [GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU] => exact (GzipLoad.Ubsan.lower_output output_contract)
  | |- _ => read_law end.
Qed.

Definition fetch_contract := GzipStage.Ubsan.lift_fetch (fetch_machine look_U_contract).

Definition read_contract : GzipRead.Spec.contract GzipRead.Ubsan.image :=
  GzipRead.Ubsan.lift (read_U fetch_contract decomp_user_U load_U).
Definition linked_read := GzipRead.Ubsan.lower read_contract.

Definition fread_contract : GzipFread.Spec.contract GzipFread.Ubsan.image :=
  GzipFread.Ubsan.lift (fread_U linked_read).
Definition arm_40_U := ClosedArmsU40.arm_40_U (GzipFread.Ubsan.lower fread_contract).
Definition getc_contract : GzipGetc.Spec.contract GzipGetc.Ubsan.image :=
  GzipGetc.Ubsan.lift (getc_U linked_read).
Definition arm_41_U := ClosedArmsU40.arm_41_U (GzipGetc.Ubsan.lower getc_contract).
Definition ungetc_contract : GzipUngetc.Spec.contract GzipUngetc.Ubsan.image :=
  GzipUngetc.Ubsan.lift (ungetc_U look_U fetch_contract).
Definition arm_42_U := ClosedArmsU40.arm_42_U (GzipUngetc.Ubsan.lower ungetc_contract).
Definition gets_contract : GzipGets.Spec.contract GzipGets.Ubsan.image :=
  GzipGets.Ubsan.lift (gets_U fetch_contract).
Definition arm_43_U := ClosedArmsU40.arm_43_U (GzipGets.Ubsan.lower gets_contract).
End Read.
