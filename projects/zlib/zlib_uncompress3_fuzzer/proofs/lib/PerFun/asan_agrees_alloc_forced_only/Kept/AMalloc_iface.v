(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMalloc_iface.v, SHA-256
   c513b45d03862c5e35c11937b2e29303b422308503749804fa597abda9aed662; items of the older library that the new framework
   lacks, in a file of their own; lemmas name the section variables that they use; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Kept/AMalloc_iface.v, SHA-256
   df8bf13e0e4fec53532dd2d3555732d221c27b7c68b9b9dd59777e3042b9da9a; with the module paths of this target. *)
(* What a run that keeps the heap (aheap_pres of the runtime's AMalloc_iface) leaves unchanged; only this target's own
  files use these lemmas. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  MonadFAndAProto ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  AsanStatementsAndWalkKit_general.
Import BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface
  AsanStatementsAndWalkKit.AMalloc_iface.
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

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.

Section CANSEC1.
Context {rc : runConstT}.
Variable CI : list (Z * Z).
Local Notation aclient_addr := (aclient_addr CI).
Local Notation aheap_pres := (aheap_pres CI).
Local Notation aclient_range := (aclient_range CI).
Lemma aheap_pres_weaken : forall LB LB' SP SP' m m',
  aheap_pres LB SP m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> aheap_pres LB' SP' m m'.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB LB' SP SP' m m' H HS HL a Ha Hc. apply H; [exact Ha|].
  destruct Hc as [Hc|[Hc|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
  - left; lia.
  - right; left; exact Hc.
  - right; right; left. exists b. split; [apply HL; exact Hb| exact Hr].
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[X|(c & A & n & Hin & X)]]; [left; lia| right; left; exact X| right; right].
    exists c, A, n. split; [apply HL; exact Hin| exact X].
Qed.
Lemma aclient_range_addr : forall LB SP A n a,
  aclient_range LB SP A n -> A <= a < A + n -> aclient_addr LB SP a.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP A n a HR Ha. unfold aclient_range, aclient_app_range, aclient_addr, in_ranges, in_block, in_fake in *.
  destruct HR as [[H|[(iv & Hiv & H1 & H2)|(c & FA & fn & Hb & H1 & H2)]] | [(b & Hb & H1 & H2) | HS]].
  - left; lia.
  - right; left; exists iv; split; [exact Hiv|lia].
  - right; right; left. exists (mkABlock (ABFake c) FA fn). split; [exact Hb| cbn; lia].
  - right; right; left; exists b; split; [exact Hb|lia].
  - right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
    destruct HS as [H|[(iv & Hiv & H1 & H2)|(c & FA & fn & Hb & H1 & H2)]].
    + left; lia.
    + right; left; exists iv; split; [exact Hiv|lia].
    + right; right. exists c, FA, fn. split; [exact Hb|lia].
Qed.
Lemma aheap_pres_bytes_at : forall LB SP m m' A bs,
  aheap_pres LB SP m m' -> bytes_at asegs m A bs -> aclient_range LB SP A (Z.of_nat (length bs)) ->
  bytes_at asegs m' A bs.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP m m' A bs HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(eapply aclient_range_addr; [exact HR|lia])) as [E _].
  rewrite E. reflexivity.
Qed.
Lemma aheap_pres_wr_at : forall LB SP m m' A n,
  aheap_pres LB SP m m' -> wr_at asegs m A n -> aclient_range LB SP A n -> wr_at asegs m' A n.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP m m' A n HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(eapply aclient_range_addr; [exact HR|lia])) as [_ W].
  apply W. apply HW. exact Hi.
Qed.
Lemma aheap_pres_rw_cells : forall LB SP m m' A cs,
  aheap_pres LB SP m m' -> rw_cells asegs m A cs -> aclient_range LB SP A (Z.of_nat (cells_size cs)) ->
  rw_cells asegs m' A cs.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP m m' A cs HP [[Hwf HB] HW] HR. split; [split; [exact Hwf|]|].
  - eapply aheap_pres_bytes_at; eauto. rewrite cells_bytes_length by assumption. exact HR.
  - eapply aheap_pres_wr_at; eauto.
Qed.
Lemma aheap_pres_stk : forall LB SP m m' lo hi,
  aheap_pres LB SP m m' -> stk asegs m lo hi -> SP <= lo -> hi <= 2^47 -> stk asegs m' lo hi.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP m m' lo hi HP ST HS HH. destruct ST as (H0 & H1 & HW). split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(left; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.
Lemma aheap_pres_shadow : forall LB SP m m' a',
  aheap_pres LB SP m m' ->
  ((ATOP <= a' < 2^47) \/ in_ranges CI a' \/ in_fake LB a') ->
  0 <= shad a' < 2^64 ->
  m' (wa (shad a')) = m (wa (shad a')).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros LB SP m m' a' HP Ha Hs. destruct (HP (shad a') Hs ltac:(right; right; right; exists a'; split; [exact
    Ha|reflexivity])) as [E _]. exact E.
Qed.
End CANSEC1.
