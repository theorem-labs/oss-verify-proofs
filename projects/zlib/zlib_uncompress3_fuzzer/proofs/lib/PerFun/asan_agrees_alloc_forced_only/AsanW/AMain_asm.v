(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_asm.v, SHA-256
   493981ad668592b0039c03d4d3e257ba077450fd160be72ef118f5be5ff68d92; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_asm.v, SHA-256
   3aa181453daa8c36aa7f1139226e45e42158a385b589cf92e88b30b4545eb93a; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  AcctCore ITreeA NodesAAndSysStepF.
Import StepFAndExecF.ExecF AcctCore ITreeA NodesAAndSysStepF.NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  AsanMachineSteps_MmapAnswers.
Import AsanMachineSteps_MmapAnswers.ModelX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require CTreeA.
Import NodesAAndSysStepF.SysStepF CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  MainFactsAsan
  MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanHandoff_general.
Import AsanHandoff_general.AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  RSimAnd8More Prog AsanProgDepsAnd2More CRSimAnd7More AsanHandoff.
Import StdioAnd5More.Monad RSimAnd8More.CMonad RSimAnd8More.CMonadX StdioAnd5More.Stdio StdioAnd5More.Driver
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
    AsanProgDepsAnd2More.ProgA
  CRSimAnd7More.ProgAC AsanProgDepsAnd2More.AsanProgDeps
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanHandoff.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  MonadFAndAProto CProtoAnd2More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto CProtoAnd2More.CProto CProtoAnd2More.CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  F_tlsgaAnd5More
  ATsafeMain.
Import F_tlsgaAnd5More.ADriver_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ATsafeMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AF_atexit_proof.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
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
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Asm.
  Variable A0 : (nat -> Z) -> alw.

  Definition RNG0 (V : nat -> Z) (mo : Model) : footprint := fp_ok (m_vm_lazy (MX mo [])) (A0 V).

  Definition adrv_stmt {rc : runConstT} : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      amain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      implMAC (RNG0 V mo) (progA_mainC AAllocAsan ASTAGE (argv_Z (in_argv inp)))
              (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) TTC ms.

  Definition A0_init_stmt : Prop :=
    forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of ASHOFF V asan_vis) p -> A0 V p.

  Section Decomposed.
    Context {rc : runConstT}.
    Variable apat : alayout -> footprint -> ProcInput -> APS -> machine_state -> Prop.
    Hypothesis APAT : forall en inp w V m ms mo,
      valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      amain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      exists L, apat L (RNG0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
    Hypothesis AMAINC : forall L RNG inp s0 ms,
      apat L RNG inp s0 ms ->
      implMAC RNG (CRSimAnd7More.DriverC.main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan)
        (runAC AAllocAsan)
                                      (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
              (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.

    Lemma adrv_of_parts : adrv_stmt.
    Proof.
      unfold adrv_stmt. intros en inp w V m ms mo Hv Hi HM HA.
      destruct (APAT en inp w V m ms mo Hv Hi HM HA) as [L HP].
      unfold progA_mainC. eapply implMAC_bind.
      - exact (AMAINC L _ inp _ ms HP).
      - cbv beta. intros code s' RNG' ms' HE. unfold CRSimAnd7More.DriverC.exit_model. apply implMAC_lift.
        apply (aexit_from_aat_exit AF_atexit_proof.funcs_on_exit_proofA code s' RNG' ms' TTC). exact HE.
    Qed.
  End Decomposed.
End Asm.

Theorem asan_implC_of_adrv : (forall rc : runConstT, @adrv_stmt ATsafeMain.A0 rc) -> asan_implC_stmt ASTAGE.
Proof. intros H rc en inp w V m ms mo Hv Hi HM HA. exact (H rc en inp w V m ms mo Hv Hi HM HA). Qed.
