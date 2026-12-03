(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR DecodeR2.
Import DecodeR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzqS GzqM GzOIPre GzRunNoWf GzRunS GzWriteRun GzPut_m
  GzPutRun GzPutRunPf GzWriteTotPf GzWriteTotWPf GzqRun GzCloseM GzCloseRunS GzCloseRunNoWf GzCloseRunNoWfPf GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS GzPutArmsS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZKillGzR GzWrReqs ArmsGzWRP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
 
Local Ltac kif48 := match goal with |- context [if ?c then _ else _] => destruct c; cbv beta iota zeta end.

 
Lemma kgz_nn_vacate48 : forall g,
  ZKillGzR.kgz_nn (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.vacate_x hk g).
Proof.
  intros g. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.vacate_x.
  destruct (GzStateS.gz_next_in g); cbv beta iota zeta; try apply ZKillGzR.kgz_nn_ret.
  kif48; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_comp_x| intros [[r1 g1] e1]]. cbv beta iota zeta.
  kif48; apply ZKillGzR.kgz_nn_ret.
Qed.

 
Lemma kgz_nn_stall48 : forall g,
  ZKillGzR.kgz_nn (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzv_stall hk g).
Proof.
  intros g. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzv_stall.
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g1; apply ZKillGzR.kgz_nn_ret].
Qed.

 
Lemma kgz_nn_tail48 : forall g r,
  ZKillGzR.kgz_nn (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzv_tail hk g r).
Proof.
  intros g r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzv_tail. cbv beta iota zeta.
  apply ZKillGzR.kgz_nn_bind; [apply kgz_nn_vacate48| intros [v g1]]. cbv beta iota zeta.
  kif48.
  - kif48; [apply kgz_nn_stall48| apply ZKillGzR.kgz_nn_ret].
  - kif48; apply ZKillGzR.kgz_nn_ret.
Qed.

 
Lemma kgz_nn_vprintf48 : forall g0 out r,
  ZKillGzR.kgz_nn (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzvprintf_x hk g0 out r).
Proof.
  intros g0 out r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzvprintf_x.
  kif48; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g1]. cbv beta iota zeta.
  apply ZKillGzR.kgz_nn_bind.
  { kif48; [apply ZKillGzR.kgz_nn_init| apply ZKillGzR.kgz_nn_ret]. }
  intros [ri g2]. cbv beta iota zeta. kif48; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind.
  { kif48; [apply ZKillGzR.kgz_nn_zero| apply ZKillGzR.kgz_nn_ret]. }
  intros [rz g3]. cbv beta iota zeta. kif48; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply kgz_nn_vacate48| intros [v g4]]. cbv beta iota zeta.
  kif48; [apply ZKillGzR.kgz_nn_ret|].
  kif48; [apply kgz_nn_stall48|].
  kif48; [apply ZKillGzR.kgz_nn_ret| apply kgz_nn_tail48].
Qed.

 
Lemma kgz_nn_gzprintf48 : forall g fmt args,
  ZKillGzR.kgz_nn (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzprintf_x hk g fmt args).
Proof.
  intros g fmt args. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzprintf_x.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.printf_pieces2 fmt args) as [[ps r]|];
    apply kgz_nn_vprintf48.
Qed.

 
Theorem gzprintf_reqs0S48 : forall g fmt args,
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.gzprintf_x hk g fmt args).
Proof. intros g fmt args. exact (GzWrReqs.reqs0S_of_kgz _ (kgz_nn_gzprintf48 g fmt args) ZHooksD.G0). Qed.

 
 
 
 
Local Ltac atom48 := idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ _) (ZHooksS.zliftS _ _ _ _) _ =>
      refine (ZLiftSRT.zliftS_RPT _ _ _ _ _); eapply gzprintf_reqs0S48
  | |- RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_hstore _ _ _ _)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_hstore _ _ _ _) _ =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_hstore; gropen
  | |- _ => gratom_prim
  end.

Theorem armP_48 :
  RSDPo (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w _. ArmsGzWRP.pctxW.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.gz_of.
  grchain_with atom48.
Qed.
