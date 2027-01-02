(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue_w7b.v, SHA-256
   cfe5367557becdc1b729fc8c88238f17897d4700ccedef0feeb9a8e0232cb84a; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue_w7b.v, SHA-256
   03620365ab9be7c265a561812ffcd24e90fe212424dafa4e36bc2efd5d4b22c3; with the module paths of this target. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import U2AKit.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma sidx_range : forall (rb op H : Z), 0 <= rb -> 0 <= op -> 0 <= (H mod 2 ^ (rb + op)) / 2 ^ rb < 2 ^ op.
Proof.
  intros rb op H Hr Ho. assert (P : 0 < 2 ^ rb) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound H (2 ^ (rb + op)) ltac:(apply Z.pow_pos_nonneg; lia)) as M.
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. lia.
Qed.
Lemma srlw_wrap_small : forall x k, 0 <= x < 2147483648 -> 0 <= k <= 31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 x) (k mod 32)) = x / 2 ^ k.
Proof.
  intros x k Hx Hk. rewrite (Z.mod_small k 32) by lia.
  replace (bv_wrap 32 x) with x by (unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296; rewrite Z.mod_small by lia; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= x / 2 ^ k <= x) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]).
  apply swrap32_small. lia.
Qed.
Lemma zext32_shift30 : forall x, 0 <= x < 4294967296 ->
  Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 30 = 4 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with (4 * 2 ^ 30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

Definition w7hide (P : Prop) : Prop := P.
Lemma w7hide_in : forall P : Prop, P -> w7hide P. Proof. intros P H. exact H. Qed.
Lemma w7hide_out : forall P : Prop, w7hide P -> P. Proof. intros P H. exact H. Qed.
