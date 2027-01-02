(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7top.v, SHA-256
   208d5a45b2682954b46a43ee56ef87a3e45042102ced66c861f42b0a8aed81db; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7top.v, SHA-256
   77f4f8cfb3c82038e4604b1b745eb928af244626caa8591f37d9d4929cdd7e5c; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  InfAGlue InfPure_entryAnd3More InfPure_w7 InfPure_w7e InfPure_w7f.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require
  InfPure_w7hAndUbFit2_data.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require InfAGlue_w7b.
Import U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More InfB_w7pull
  Inf_w7lenrAnd2More InfB_len13S InfB_len2 Inf_len5AndInf_len4 InfB_len5b InfB_len3 Inf_dist5And4More InfB_lenx
  InfB_lenFS InfB_lenF InfB_distx InfB_dist1AndInfB_dist6 InfB_match3.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16 InfB_w7pull
  InfB_w7tabAnd3More.InfB_w7ltab Inf_w7lenrAnd2More.InfB_w7lenr InfB_len13S InfB_len2 Inf_len5AndInf_len4.InfB_len4
  Inf_len5AndInf_len4.InfB_len5 InfB_len5b InfB_len3 Inf_dist5And4More.InfB_len1 InfB_lenx InfB_lenFS
  Inf_dist5And4More.InfB_len6 Inf_w7lenrAnd2More.InfB_len_
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B.InfB_lenF InfB_distx
  InfB_dist1AndInfB_dist6.InfB_dist6 InfB_match3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require
  U2Iface_fit2AndIt_glue.
Import U2Iface_fit2AndIt_glue.U2BIface_fit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require Import U2BKit U2BKit_p04 InfBTraps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.

Section CANSEC1. Context {rc : runConstT}.
Section T.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Notation GARMG Lb X :=
    (forall L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly,
       garm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Notation ARMG Lb X :=
    (forall L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh, rng_fs L RNG -> atmost1_c2 LB -> tp = Z_to_bv 64 ATP ->
     forall cx ly, l_SP ly + 16 < al_top L -> rng RNG (l_lo ly) (al_top L - l_lo ly) ->
     arm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).
  Lemma HMATCH : GARMG 0x92318 MATCH.
  Proof. intros. apply match_garm. Qed.
  Hypothesis IFAST : inflate_fast_stmtA.
  Lemma HFAST : forall L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly,
    LFAST_STMT AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh cx ly.
  Proof. intros. apply lfast. exact IFAST. Qed.

  Lemma g_DISTEXT : GARMG 0x8e72c DISTEXT.
  Proof. intros. apply distx_garm. apply HMATCH. Qed.
  Lemma g_DIST : GARMG 0x91d9c DIST.
  Proof. intros. apply dist_garm. apply HMATCH. Qed.
  Lemma g_LENEXT : GARMG 0x8e74c LENEXT.
  Proof. intros. apply lenx_garm. apply g_DIST. Qed.
  Lemma g_LEN : GARMG 0x9174c LEN.
  Proof. intros. apply len_garm; [apply g_DIST| apply HFAST]. Qed.
  Lemma g_LEN_ : GARMG 0x91730 LEN_.
  Proof. intros. apply len__garm. apply g_LEN. Qed.

  Theorem A_MATCH : ARMG 0x92318 MATCH.   Proof. intros. apply garm_arm. apply HMATCH. Qed.
  Theorem A_DISTEXT : ARMG 0x8e72c DISTEXT. Proof. intros. apply garm_arm. apply g_DISTEXT. Qed.
  Theorem A_DIST : ARMG 0x91d9c DIST.     Proof. intros. apply garm_arm. apply g_DIST. Qed.
  Theorem A_LENEXT : ARMG 0x8e74c LENEXT. Proof. intros. apply garm_arm. apply g_LENEXT. Qed.
  Theorem A_LEN : ARMG 0x9174c LEN.       Proof. intros. apply garm_arm. apply g_LEN. Qed.
  Theorem A_LEN_ : ARMG 0x91730 LEN_.     Proof. intros. apply garm_arm. apply g_LEN_. Qed.
End T.
End CANSEC1.
