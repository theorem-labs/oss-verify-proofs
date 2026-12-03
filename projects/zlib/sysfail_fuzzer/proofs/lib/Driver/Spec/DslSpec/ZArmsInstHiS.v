(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf GzCloseRunNoWfPf GzSetparamsRunPf GzPutRunPf
  GzCompRunPf GzWritePf GzWriteRunPf GzPrintfRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzRdRun39 GzReadDinv39S GzRdDinvS GzWriteDinvS
  GzPrintfDinvS GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift ZArmsGenS ZArmsInstD ZArmsInstHi ZArmsModelS.
Open Scope Z_scope.

 
#[local] Abbreviation P48 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_free
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.ps_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.set_so_ps).

 
Ltac hisconv := cbv beta iota zeta delta [ZArmsGenS.z_stepS_allP N.leb N.compare Pos.compare Pos.compare_cont ZArmsInstD.PS].

 
Theorem adk44_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 44%N.
Proof.
  intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
  exact (GzWriteDinvS.ad_step_44 GzWritePf.gzwrite_run sc).
Qed.

Theorem adk48_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 48%N.
Proof.
  intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
  exact (GzPrintfDinvS.ad_step_48 GzPrintfRunPf.gzprintf_run).
Qed.

Section HiS.
   
  Hypothesis GETS : GzGetsDinv43S.gzgets_run_stmt.
  Hypothesis GZREAD_RUN : GzRdRun39.gzread_run_stmt.
  Hypothesis GZFREAD_RUN : GzRdDinvS.gzfread_run_stmt.
  Hypothesis GZGETC_RUN : GzRdDinvS.gzgetc_run_stmt.
  Hypothesis GZUNGETC_RUN : GzRdDinvS.gzungetc_run_stmt.

  Theorem adk39_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 39%N.
  Proof using GZREAD_RUN.
    intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
    exact (GzReadDinv39S.ad_step_39 GZREAD_RUN GzCloseRunNoWfPf.gzclose_run_nowf_pf).
  Qed.

  Theorem adk40_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 40%N.
  Proof using GZFREAD_RUN.
    intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
    exact (GzRdDinvS.ad_step_40 GZFREAD_RUN).
  Qed.

  Theorem adk41_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 41%N.
  Proof using GZGETC_RUN.
    intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
    exact (GzRdDinvS.ad_step_41 GZGETC_RUN).
  Qed.

  Theorem adk42_S : forall sc, ZArmsInstHi.AD_k_stmt P48 sc 42%N.
  Proof using GZUNGETC_RUN.
    intros sc. unfold ZArmsInstHi.AD_k_stmt. hisconv.
    exact (GzRdDinvS.ad_step_42 GZUNGETC_RUN).
  Qed.

  Theorem ad_hi_S : forall sc, ZArmsInstD.AD_HI_stmt P48 sc.
  Proof using GETS GZREAD_RUN GZFREAD_RUN GZGETC_RUN GZUNGETC_RUN.
    intros sc.
    exact (ZArmsInstHi.ad_hi P48 sc GzCloseRunNoWfPf.gzclose_run_nowf_pf
      (GzSetparamsRunPf.gzsetparams_run GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs)
      GETS
      (GzPutRunPf.gzfwrite_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr)
      (GzPutRunPf.gzputc_run GzCompRunPf.gz_zero_run_fine_pb GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr)
      (GzPutRunPf.gzputs_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr)
      GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_zero_run_fine GzReadRunPf.gz_look_runB
      (adk39_S sc) (adk40_S sc) (adk41_S sc) (adk42_S sc) (adk44_S sc) (adk48_S sc)).
  Qed.

   
  Theorem dkeep_S : forall sc zser_def zser_inf zser_gz zser_fd k, (k < 59)%N ->
    DinvLift.dinv_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG
      zser_def zser_inf zser_gz zser_fd k.
  Proof using GETS GZREAD_RUN GZFREAD_RUN GZGETC_RUN GZUNGETC_RUN.
    intros sc zser_def zser_inf zser_gz zser_fd k _.
    exact (ZArmsInstD.dinv_keep_all_inst P48 sc GzCloseRunNoWfPf.gzclose_run_nowf_pf (ad_hi_S sc)
      zser_def zser_inf zser_gz zser_fd k).
  Qed.
End HiS.
