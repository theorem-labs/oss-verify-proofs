(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzWriteRun GzWriteRunPf GzCompRunPf GzStateS GzReadM GzReadRun
  GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ArmStmtS GzCallConcP GzRepsC GzOpenS GzWriteS GzWriteDS GzSetparamsS
  GzReadP DPSImg RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdParamsNiHzP ZdBlockNiZcPC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SnprintfDynSL_proof strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP GzErrorSpecDP GzZeroCompCloseP GzRfInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmGlueP38.
Open Scope Z_scope.

 
#[local] Ltac cmpc := vm_compute; first [ discriminate | (let H := fresh "H" in intro H; discriminate H) ].

Lemma cl_gzsp : forall (rc : runConstT),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzSetparamsS.gzsetparams_stmtP rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzsetparams OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP38.SP38_P.
Proof.
  intros rc.
  eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP38.gzsp_at_SP38_P rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P).
  all: first
    [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.gz_write_lfr
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzZeroCompCloseP.zzero_at5_S rc)
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzZeroCompCloseP.zcomp_at5_c_S rc)
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdBlockNiZcPC.dpt_ni_zc_closed rc)
    | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzErrorSpecDP.gz_error_spec_s_stmtD_P rc
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SnprintfDynSL_proof.snprintf_dyn_proofSL
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e (fun _ _ => False)
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P ltac:(cmpc))
    | (split; apply Z.leb_le; vm_compute; reflexivity) ].
Qed.

Lemma cl_gzsp_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmGlueP38.SP38_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.ARM_STACK_S.
Proof.
  split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma cl_gzrf : forall (rc : runConstT), forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadP.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRun.gz_rdW g ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.COPY ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_avail_in g = 0) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g = 0 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.LOOK /\
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_again g = 0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzEAKeepLoad.gz_ea g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC m L p g.
Proof.
  intros rc.
  exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzRfInstP.gz_rf_instP.
Qed.
