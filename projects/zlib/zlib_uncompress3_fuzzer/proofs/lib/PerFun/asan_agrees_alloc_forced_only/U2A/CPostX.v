(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/CPostX.v, SHA-256
   02e39e45d13a4d8c6c444c5f996a345acff5d5a37335e63200bc4d10491a74d9; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/CPostX.v, SHA-256
   be82a07cb1671f0c9e34ab84c5627ce99e2b2a85fe575c7a58c4473d02625c5b; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  RSimAnd8More.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  CTreeA.
Import StepFAndExecF.ExecF ITreeA CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  MonadFAndAProto CProtoAnd2More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto CProtoAnd2More.CProto.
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
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section PostF.
Variable segs : list Segment.
Variable at_node : node -> footprint -> machine_state -> Prop.
Variable fstep : node -> resp -> footprint -> footprint -> Prop.

Lemma implFC_post_evtF : forall {R} (c : ctree node R) RNG (Q Q' : R -> footprint -> machine_state -> Prop) ms,
  implFC segs at_node fstep RNG c Q' ms ->
  (forall r RNG' ms', Q' r RNG' ms' -> evtF segs RNG' (Q r RNG') ms') ->
  implFC segs at_node fstep RNG c Q ms.
Proof.
  intros R c. induction c as [r|n k IH|a IHa b IHb]; intros RNG Q Q' ms H K; cbn in *.
  - eapply evtF_cut; [exact H|]. cbv beta. intros ms' H'. apply K. exact H'.
  - eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' HF. eapply IH; [apply Hk; exact HF| exact K].
  - eapply evtF_mono; [exact H|]. intros ms1 [Hl|Hr]; [left; eapply IHa; eauto| right; eapply IHb; eauto].
Qed.
End PostF.

Section CANSEC1. Context {rc : runConstT}.
Lemma implMAC_post_evtF : forall {St A} RNG (mc : MC St A) (s : St) (Q Q' : A -> St -> footprint -> machine_state -> Prop) ms,
  implMAC RNG mc s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> evtF asegs RNG' (Q a s' RNG') ms') ->
  implMAC RNG mc s Q ms.
Proof.
  intros St A RNG mc s Q Q' ms H K. unfold implMAC in *. eapply implFC_post_evtF; [exact H|].
  intros [|[a s']] RNG' ms' HQ; cbn in HQ |- *; [apply evtF_done; exact I| apply K; exact HQ].
Qed.
End CANSEC1.
