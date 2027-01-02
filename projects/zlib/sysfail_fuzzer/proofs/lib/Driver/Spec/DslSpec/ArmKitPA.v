(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Record mfSA (k : Z) (d d' : DSA) : Prop := mkMfSA {
  mf_progA : d_prog d' = d_prog d;  mf_cfgA : d_cfg d' = d_cfg d;  mf_op_offA : d_op_off d' = d_op_off d;  mf_feA : d_fe d' = d_fe d;
  mf_repeatsA : d_repeats d' = d_repeats d;  mf_terseA : d_terse d' = d_terse d;  mf_step_maxA : d_step_max d' = d_step_max d;
  mf_budgetA : d_budget d' = d_budget d;  mf_stepsA : d_steps d' = d_steps d;  mf_n_okA : d_n_ok d' = d_n_ok d;
  mf_n_liberrA : d_n_liberr d' = d_n_liberr d;  mf_n_skipA : d_n_skip d' = d_n_skip d;  mf_sawA : d_saw_liberr d' = d_saw_liberr d;
  mf_last_rcA : d_last_rc d' = d_last_rc d;  mf_n_chkA : d_n_chk d' = d_n_chk d;  mf_n_failA : d_n_fail d' = d_n_fail d;
  mf_failedA : d_failed d' = d_failed d;  mf_alloc_baseA : d_alloc_base d' = d_alloc_base d;  mf_sched32A : d_sched32 d' = d_sched32 d;
  mf_alloc_nA : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k;
  mf_pcA : d_pc d <= d_pc d' <= d_fe d;
  mf_out_bytesA : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  mf_out_writtenA : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  mf_outA : exists new, d_out d' = new ++ d_out d;
  mf_arenaA : exists new, d_arena d' = new ++ d_arena d;
  mf_arena_callsA : (d_arena_calls d <= d_arena_calls d')%N }.


Lemma mf_reflA : forall k d, 0 <= k -> d_pc d <= d_fe d -> mfSA k d d.
Proof. intros k d Hk Hpc. constructor; try reflexivity; try lia; try (exists []; reflexivity). Qed.


Lemma mf_transA : forall k1 k2 d d' d'', mfSA k1 d d' -> mfSA k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mfSA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B Hk1 Hk2. destruct A, B. constructor; try congruence; try lia.
  - destruct mf_outA0 as [n1 E1], mf_outA1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mf_arenaA0 as [n1 E1], mf_arenaA1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.


Lemma mf_monoA : forall k k' d d', mfSA k d d' -> k <= k' -> mfSA k' d d'.
Proof. intros k k' d d' A Hk. destruct A; constructor; auto; lia. Qed.
