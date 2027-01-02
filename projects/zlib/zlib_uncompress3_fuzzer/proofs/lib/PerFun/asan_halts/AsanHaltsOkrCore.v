(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts_any_exit/AsanMain.v and projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts_any_exit/BaseAsanU2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67: theorem halts_asanC of AsanMain.v as halts_asan_okr_core, with the exit set Exits.ok_or_refused in place of AnyExit.codes, asan_halts/HaltsC.v's halts_of_srealizes_C in place of halts_of_srealizes, the trace family TAC source_alloc_limit in place of TAC (2^31), asan_sideC_main of the closed instances at source_alloc_limit, and tac_ends_okr of asan_halts/AsanHaltsOkr.v in place of tree_traces_ends_in_any; theorem halts_asan_u2 of BaseAsanU2.v as halts_asan_okr, with Exits.ok_or_refused in place of AnyExit.codes and halts_asan_okr_core in place of halts_asan_u2_core. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts/AsanHaltsOkrCore.v, SHA-256
   7f48048c42f5db0aad4aef68ca6e215dc2ee0af43de5fa3abb2f6b8a797b574d; loads name the new library's files; tactic settings
   that came from other files are Local lines; the exit codes come from the program's model (ck/AsanHalts.v), not from a
   second walk; the plain walk is the one of ck/PlainWalkToday.v; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_halts/AsanHaltsOkrCore.v, SHA-256
   4cdedef6fe45f775d9409ec85c3f9722360ddf2a2fa2c7d14bc2c2f8a81e0ece; with the module paths and names of this target. *)
(** * asan_halts.AsanHaltsOkrCore: the ASan build halts with status 0 or 2, the halting core and the theorem

    The halting core [halts_asan_okr_core] is the proof of [AsanMain.halts_asanC] of [asan_agrees_alloc_forced_only] at
    [source_alloc_limit] with the exit set [Exits.ok_or_refused]: the walk [asan_sideC_main], lifted to the run's first
    configuration by [asan_side_srz_lim], realizes the trace family [ZTopC.TAC], and [ck/AsanHalts.prog_ends_okr] shows
    that every exit of that family has status 0 or 2. The forced-only statement at the shipped budget, [halts_asan_okr],
    is read off the core by monotonicity in the configuration, as [BaseAsanU2.halts_asan_u3] reads the library's own
    statement for any exit. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopLevel
  ZTopCAndZTop.
Import TopLevel ZTopCAndZTop.ZTopC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  AcctCore ITreeALiftAndTopLevelGen ITreeA NodesAAndSysStepF.
Import StepFAndExecF.ExecF AcctCore ITreeALiftAndTopLevelGen.TopLevelGen ITreeA NodesAAndSysStepF.NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  AsanMachineSteps_MmapAnswers.
Import AsanMachineSteps_MmapAnswers.ModelX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require CTreeA.
Import NodesAAndSysStepF.SysStepF CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import HaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  MainFactsAsan
  MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  RSimAnd8More Prog AsanProgDepsAnd2More CRSimAnd7More EquivPAAnd2More AsanOK AsanHandoff LB_MainAndModelOKC.
Import StdioAnd5More.Monad RSimAnd8More.CMonad
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
    AsanProgDepsAnd2More.ProgA
  CRSimAnd7More.ProgC CRSimAnd7More.ProgAC EquivPAAnd2More.EquivPA AsanProgDepsAnd2More.AsanProgDeps AsanOK
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanHandoff
  LB_MainAndModelOKC.ModelOKC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  MonadFAndAProto CProtoAnd2More ATsafeMain.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto CProtoAnd2More.CProto
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ATsafeMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore
  FOStep.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import AsanHalts.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import AsanMain.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeHaltsA.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.ImgFacts.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.PlainWalkToday.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AMain_u2closed.
From OSSVerify.Core Require Shapes.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.AsanHalts.

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.
Local Notation lim_p_A := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.ImgFacts.lim_p.
Local Notation plain_closed_A :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.PlainWalkToday.plain_walk_today.
Local Notation impl_u3_A := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AMain_u2closed.asan_implC_u3.

Theorem halts_asan_okr_core :
  halts_core alloc_forced_cfg source_alloc_limit OKR (mkImage asegs a_init_pc a_phdrs).
Proof.
  apply (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.AsanHalts.halts_of_srealizes_C asegs a_init_pc
    a_phdrs OKR
    (TAC source_alloc_limit)).
  intros en inp Hv Hi. cbv zeta. split.
  - exact (asan_side_srz_lim (TAC source_alloc_limit) source_alloc_limit (Z.le_refl _)
             (asan_sideC_main plain_closed_A _ impl_u3_A source_alloc_limit lim_p_A) en inp Hv
             (valid_input_either_of_valid_input inp Hi)).
  - exact (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.AsanHalts.prog_ends_okr D0 psegs PREAD_STAGE inp
    (toP
    en) _).
Qed.

(** The forced-only statement at the shipped budget, read off the core by monotonicity in the configuration. *)
Theorem halts_asan_okr :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OKR (mkImage asegs a_init_pc a_phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_asan_okr_core).
Qed.
