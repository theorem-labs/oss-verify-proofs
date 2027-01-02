(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_u2closed.v, SHA-256
   c78b931d834663dea3e3869b524ab511baae43743d69b2b0f62c49f5601bbd7d; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_u2closed.v, SHA-256
   c6fdac9d90c2c362a5e9d7f8f42205b7205b808fecceb56b97262888155512f7; with the module paths and names of this target; the
   harness's fake stack frame is of class 0. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require ZTopCAndZTop
  AsanMain.
Import ZTopCAndZTop.ZTopC AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C7_Iface.
Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
Import AsanStatementsAndWalkKit.AMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AFake_iface
  AHarness_iface F_tlsgaAnd5More.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AFake_iface
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AHarness_iface
  F_tlsgaAnd5More.ADriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  AFake_inst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AMain_closedAnd3More.
Import AMain_closedAnd3More.AMain_closed AMain_closedAnd3More.AMain_closedI.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C7_12.
Import C7_12.AFreeAll.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFake_arep1AndAClient_inst.
Import AMain_closedAnd3More.AMain_final AFake_arep1AndAClient_inst.AClient_inst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2IfaceAnd2More
  InfGlueEAnd3More AHarnessIface InitA InfA_entryAndEndA InfA_closed HarnA.
Import U2IfaceAnd2More.U2AIface InfGlueEAnd3More.InfAIface AHarnessIface InitA InfA_entryAndEndA.EndA InfA_closed
  HarnA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CANSEC1. Context {rc : runConstT}.
  Notation AIF := (AI_of (@AHI_free rc)).

  Theorem inflate_closed_u1 : forall haswin, inflate_stmtA AIF afake_rng haswin.
  Proof.
    exact (inflate_closed AIF fflag afake_rng (inst_fake_flag AHI_free) (inst_fake_release AHI_free) (inst_SM0 AHI_free) (inst_SM2 AHI_free)).
  Qed.

  Theorem harness_closed_u1 : fuzz_oneA_stmt AIF afake_rng.
  Proof.
    apply (harness_closed AIF fflag afake_rng);
      first [ exact (inst_fake_flag AHI_free) | exact (inst_fake_release AHI_free) | exact inst_rng_fs_mono
            | exact (inst_SM0 AHI_free) | exact (inst_SM2 AHI_free)
            | exact (inflateInit_proofA AIF) | exact (inflate_closed_u1 true) | exact (inflate_closed_u1 false) | exact (inflateEnd_proofA AIF)
            | exact (inst_OBC AHI_free) | exact (inst_VCL AHI_free) | exact (inst_TABC1 AHI_free) | exact (inst_TABC2 AHI_free) | exact (inst_CI_LO AHI_free) ].
  Qed.
End CANSEC1.

Theorem asan_implC_u1 : asan_implC_stmt ASTAGE.
Proof. apply asan_implC_final. intros rc. exact (@harness_closed_u1 rc). Qed.
