(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunNoWf GzSetparamsRun GzPutRun GzWriteRun GzReadRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInstD DinvKeep35 DinvKeep58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgDinv36S GzCfgDinv37S GzCfgDinv38S GzGetsDinv43S GzPutDinvS
     DinvGz4951S DinvGzqS DinvGzqL DinvGzqD DinvSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation ZMDP := (DslMonad.MD PState bptr zt zobj Z).

 
Ltac zconv := cbv beta iota zeta delta [ZArmsGenS.z_stepS_allP N.leb N.compare Pos.compare Pos.compare_cont ZArmsInstD.PS].

Section Hi.
  Variables (p48 : ZMDP) (sc : Z).

   
  Definition AD_k_stmt (k : N) : Prop := keeps_dinv ZArmsInstD.PS (ZArmsGenS.z_stepS_allP p48 sc k).

  Theorem ad_hi :
    GzCloseRunNoWf.gzclose_run_nowf_stmt ->
    GzSetparamsRun.gzsetparams_run_stmt ->
    GzGetsDinv43S.gzgets_run_stmt ->
    GzPutRun.gzfwrite_run_stmt -> GzPutRun.gzputc_run_stmt -> GzPutRun.gzputs_run_stmt ->
    GzWriteRun.gz_comp_run_L_stmt -> GzWriteRun.gz_zero_run_fine_stmt ->
    GzReadRun.gz_look_runB_stmt ->
    AD_k_stmt 39 -> AD_k_stmt 40 -> AD_k_stmt 41 -> AD_k_stmt 42 -> AD_k_stmt 44 -> AD_k_stmt 48 ->
    ZArmsInstD.AD_HI_stmt p48 sc.
  Proof.
    intros RUN SETP GETS FW PC PSS CL ZF LK A39 A40 A41 A42 A44 A48 k Hk.
    destruct k as [|p]; [exfalso; lia|].
    do 6 (try (destruct p as [p|p|]); try (exfalso; lia)).
    all: lazymatch goal with |- keeps_dinv _ (ZArmsGenS.z_stepS_allP _ _ ?n) =>
      lazymatch n with
      | 28%N => zconv; exact DinvSysS.ad_step_28 | 29%N => zconv; exact DinvSysS.ad_step_29
      | 30%N => zconv; exact (DinvSysS.ad_step_30 RUN) | 31%N => zconv; exact DinvSysS.ad_step_31
      | 32%N => zconv; exact DinvSysS.ad_step_32 | 33%N => zconv; exact (DinvSysS.ad_step_33 RUN)
      | 34%N => zconv; exact DinvSysS.ad_step_34 | 39%N => exact A39 | 40%N => exact A40 | 41%N => exact A41
      | 42%N => exact A42 | 44%N => exact A44 | 48%N => exact A48
      | 35%N => zconv; exact (DinvKeep35.ad_step35 RUN)
      | 36%N => zconv; exact (GzCfgDinv36S.ad_step_36 RUN)
      | 37%N => zconv; exact GzCfgDinv37S.ad_step_37
      | 38%N => zconv; exact (GzCfgDinv38S.ad_step_38 SETP)
      | 43%N => zconv; exact (GzGetsDinv43S.ad_step_43 GETS)
      | 45%N => zconv; exact (GzPutDinvS.ad_step_45 FW sc)
      | 46%N => zconv; exact (GzPutDinvS.ad_step_46 PC)
      | 47%N => zconv; exact (GzPutDinvS.ad_step_47 PSS)
      | 49%N => zconv; exact (DinvGz4951S.ad_step_49 CL ZF)
      | 50%N => zconv; exact DinvGz4951S.ad_step_50
      | 51%N => zconv; exact DinvGz4951S.ad_step_51
      | 52%N => zconv; exact DinvGzqS.ad_step_52
      | 53%N => zconv; exact DinvGzqL.ad_step_53
      | 54%N => zconv; exact DinvGzqS.ad_step_54
      | 55%N => zconv; exact (DinvGzqD.ad_step_55 LK)
      | 56%N => zconv; exact DinvGzqL.ad_step_56
      | 57%N => zconv; exact DinvGzqS.ad_step_57
      | 58%N => zconv; exact (DinvKeep58.ad_step58 RUN)
      end end.
  Qed.
End Hi.
