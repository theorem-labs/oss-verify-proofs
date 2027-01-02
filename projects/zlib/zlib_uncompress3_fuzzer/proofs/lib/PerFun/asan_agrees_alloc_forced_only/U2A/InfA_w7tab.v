(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAIface.v, SHA-256
   62042fd097f3543520240c7ab9e5d84d6e9d9553a7581fb42f55749ae57d68dd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AIfaceS.v, SHA-256
   b80b72af8c97c2eacdc117feccccc34a15374573d7beee4977fd67ceb9eb9852 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/AdlUIface.v, SHA-256
   490c21e1826651dc5c929eaab92f3a675c0261af7c284163a13ebab3a9e46c37 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue_p04.v, SHA-256
   8b58492eb5270c30eba05de637b784dddb4a48b44e6445d052524a1d8367d49c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_w7tab.v, SHA-256
   6297c9a4aceb6b60c19cc6a4cf72d059c210edba8e47233ad2cf40d1a2243e0b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlueE.v, SHA-256
   24de1ea881d39cac8b8e678e7abed0ca440a6680b93477e5cd0036e57315b564 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_cldone_base.v, SHA-256
   a3e9037ec981f85d9b493c428b8aecde96bbb55d3239951f0e56baad1aee599f; 7 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlueEAnd6More.v, SHA-256
   d9632cba298eafee767f0b2c7efccb025eab915d56783d97d55b50fe3ead85a7; one module of it, as a file of its own; loads and
   names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_w7tab.v, SHA-256
   a9aeb0a8ba6de0f4103637b9d94b8f7ead3494fb115bb5484ea692058338037a; with the module paths of this target. *)
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
Import StepFAndExecF.ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More InfABase InfATables.
Import U2AShadow U2AArrAnd3More.U2AArr InfABase
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables.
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

Section CANSEC1. Context {rc : runConstT}.
Definition dtab (m : amem) (TA nd : Z) (rd : Z -> Z) : Prop :=
  forall i, 0 <= i < nd ->
    0 <= rd i < 4294967296
    /\ ov_read_bytes asegs m (Z_to_bv 64 (TA + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (rd i))]
    /\ ov_read_bytes asegs m (Z_to_bv 64 (TA + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (rd i))]
    /\ ov_read_bytes asegs m (Z_to_bv 64 (TA + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (rd i)))).

Lemma dtab_dyn : forall m S cf o nd,
  f32arr asegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) ->
  0 <= o -> 0 <= nd -> o + nd <= 1444 ->
  dtab m (S + 1384 + 4 * o) nd (rdc cf (CDyn o)).
Proof.
  intros m S cf o nd FA RN Ho Hn Hon i Hi. unfold rdc. unfold N_CODES in RN.
  assert (R : 0 <= cf (o + i) < 4294967296) by (apply RN; lia).
  split; [exact R|].
  pose proof (codes_read_op m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R0.
  pose proof (codes_read_bits m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R1.
  pose proof (codes_read_val m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R2.
  replace (S + 1384 + 4 * (o + i)) with (S + 1384 + 4 * o + 4 * i) in R0, R1, R2 by lia.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.
Lemma dtab_lenfix : forall m, mem_inv asegs m -> dtab m 149600 512 (rdc (fun _ => 0) CLenfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (lenfix_nth i Hi) as [_ R].
  split; [exact R|]. split; [exact (lenfix_read_op m i MI Hi)| split; [exact (lenfix_read_bits m i MI Hi)| exact (lenfix_read_val m i MI Hi)]].
Qed.
Lemma dtab_distfix : forall m, mem_inv asegs m -> dtab m 152160 32 (rdc (fun _ => 0) CDistfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (distfix_nth i Hi) as [_ R].
  split; [exact R|]. split; [exact (distfix_read_op m i MI Hi)| split; [exact (distfix_read_bits m i MI Hi)| exact (distfix_read_val m i MI Hi)]].
Qed.


Lemma tab_sh0 : forall m XT NS a,
  shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> XT <= a < XT + 8 * NS -> 0 <= XT ->
  ov_read_bytes asegs m (Z_to_bv 64 (Z.shiftr a 3 + 2147450880)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m XT NS a SB X8 Ha X0. apply (ov_read1_sh0 asegs m _ _ a SB).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma tab_sh_acc : forall RNG XT NS a,
  rng RNG (Z.shiftr XT 3 + 2147450880) NS -> XT mod 8 = 0 -> XT <= a < XT + 8 * NS -> 0 <= XT ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG XT NS a R X8 Ha X0. apply (rng_acc_litZ RNG _ NS _ 1%nat 1 R eq_refl); [lia|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma pay_sh_acc : forall RNG D n a,
  rng RNG (Z.shiftr D 3 + 2147450880) (n / 8 + 1) -> D mod 8 = 0 -> 0 <= D -> D <= a < D + n ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG D n a R D8 D0 Ha. apply (rng_acc_litZ RNG _ (n / 8 + 1) _ 1%nat 1 R eq_refl); [lia|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma code_op_range : forall c, 0 <= code_op c < 256.
Proof. intros c. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall c, 0 <= code_bits c < 256.
Proof. intros c. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall c, 0 <= code_val c < 65536.
Proof. intros c. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
End CANSEC1.
