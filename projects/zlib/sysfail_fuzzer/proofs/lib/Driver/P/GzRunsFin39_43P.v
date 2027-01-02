(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSD GzRunsAllD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZArmsRun39P ZArmsRun40_43P.
Open Scope Z_scope.

Theorem armPS_39 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 39.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 39
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun39P.armPSD_39 GZ sc)).
Qed.
Theorem armPS_40 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 40.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 40
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armPSD_40 GZ sc)).
Qed.
Theorem armPS_41 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 41.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 41
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armPSD_41 GZ sc)).
Qed.
Theorem armPS_42 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 42.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 42
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armPSD_42 GZ sc)).
Qed.
Theorem armPS_43 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 43.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru sc 43
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armPSD_43 GZ sc)).
Qed.
Theorem armLS_39 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 39.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 39
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun39P.armLSD_39 GZ sc)).
Qed.
Theorem armLS_40 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 40.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 40
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armLSD_40 GZ sc)).
Qed.
Theorem armLS_41 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 41.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 41
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armLSD_41 GZ sc)).
Qed.
Theorem armLS_42 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 42.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 42
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armLSD_42 GZ sc)).
Qed.
Theorem armLS_43 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 43.
Proof.
  intros GZ sc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru sc 43
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZArmsRun40_43P.armLSD_43 GZ sc)).
Qed.
