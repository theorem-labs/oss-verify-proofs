(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadPW2 GzRocDS AddrPS GzWriteDS
  RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP GzReadErrStepP GzReadAsmClP GzErrorSpecDP.
Open Scope Z_scope.

Section Close.
  Context {rc : runConstT}.

   
  Lemma gzerr_hyp_P : GzReadErrStepP.GZERR_HYP (rc:=rc).
  Proof.
    exact (@GzErrorSpecDP.gz_error_spec_s_stmtD_P rc strlen_spec_r2_proof.strlen_spec_r2 (@RF_mallocE.rmalloc_spec_e rc)
             SnprintfDynSL_proof.snprintf_dyn_proofSL (@RF_freeE.rfree_spec_e rc) GzReadLoopInvP.ROSTR
             GzWriteDS.GZERROR_DEPTH_P ltac:(apply Z.leb_le; vm_compute; reflexivity)).
  Qed.

  Hypothesis H_FETCH : GzReadLoopInvP.FETCH_HYP (rc:=rc).
  Hypothesis H_DECU : GzReadLoopInvP.DECU_HYP (rc:=rc).

  Theorem gz_read_PG :
    @GzReadPW2.gz_read_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using H_FETCH H_DECU.
    exact (GzReadAsmClP.gz_read_PC gzerr_hyp_P H_FETCH H_DECU).
  Qed.
End Close.
