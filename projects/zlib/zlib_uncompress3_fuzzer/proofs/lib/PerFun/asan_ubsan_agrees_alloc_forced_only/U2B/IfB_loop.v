(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_loop.v, SHA-256
   96a9ccb940f76be8f0e002d06ace3e483c3c1952cf823cf85e22c267c8e779e0; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_loop.v, SHA-256
   a396a5ce4fe928fdc020a80638b5175f81f30c59bd11bbf3a661c781392ef623; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
Import Shadow StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More.
Import U2AShadow U2AArrAnd3More.U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
Import U2AArrAnd3More.IfAPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  IfB_baseAndIfB_wdefs IfBKit IfB_err IfB_exit IfB_iter.
Import U2BObj IfB_baseAndIfB_wdefs.IfB_base IfBKit IfB_baseAndIfB_wdefs.IfB_wdefs IfB_err
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B.IfB_exit IfB_iter.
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

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (sp : word).
  Notation SP := (bv_unsigned sp).
  Variables (lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Variables (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Hypothesis WINF : if_window_stmt RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                                   sd id ni ai no ao msg mode hw bw.
  Notation ST := (fms SP Zs S D n OB osz la da gp tp FR fc).
  Notation INV m fo := (if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo).
  Notation AT_EXIT := (at_exit FR fc gp tp SP Zs S D n OB osz Wd wsz whave wnext lb db la da bo m1 sd id ni ai no ao hw bw).

  Definition loop_post (ci co bits : Z) : machine_state -> Prop :=
    fun ms' => exists (mode' : word) (ci' co' hold' bits' : Z),
      AT_EXIT mode' ci' co' hold' bits' ms'
      /\ ci <= ci' <= n /\ co <= co' <= osz /\ 0 <= bits' <= 40 /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' <= 8 * (n - ci) + bits - 1 /\ 8 * ci - bits <= 8 * ci' - bits'
      /\ (mode' = mode \/ mode' = Z_to_bv 64 16191 \/ mode' = Z_to_bv 64 16209).

  Lemma if_loop : forall (N : nat) (m : amem) (fo : Z -> Z) (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    INV m fo -> (Z.to_nat (fW n osz ci bits co) <= N)%nat ->
    0 <= ci -> ci + 6 <= n -> 0 <= bits <= 40 -> bits <= 8 * ci -> 0 <= hold < 2 ^ bits -> bo <= co -> co + 258 <= osz ->
    evtF bsegs RNG (loop_post ci co bits) (ST x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x981a8 m).
  Proof using All.
    induction N as [|N IH]; intros until bits; intros INV0 HN CI0 CI6 BITS B8 HOLD BCO CO258.
    { unfold fW in HN. lia. }
    assert (BO0 : 0 <= bo) by (destruct CX as (_ & (_ & _ & _ & _ & X & _) & _); exact X).
    eapply evtF_cut.
    { eapply (if_iter RNG FR fc gp tp SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1
                      sd id ni ai no ao msg mode hw bw CX WINF m fo x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits INV0); lia. }
    cbv beta. intros ms2 (ci2 & co2 & hold2 & bits2 & CI2 & CO2 & BITS2 & HOLD2 & A2 & Q2 & CASE).
    destruct CASE as [(m2 & y5 & y7 & y10 & y11 & y14 & y15 & y19 & y24 & y28 & y29 & y30 & fo2 & -> & INV2) | (mode' & MODE' & HE)].
    -
      eapply (if_latch RNG FR fc gp tp sp lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1 CX
                       m2 y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30 ci2 co2 hold2 bits2); [lia| lia| |].
      + intros C6 C258. eapply evtF_mono.
        { eapply (IH m2 fo2 _ y7 y10 y11 y14 y15 y24 y28 y29 y30 ci2 co2 hold2 bits2 INV2); try lia. unfold fW in *. lia. }
        cbv beta. intros ms3 (mode3 & ci3 & co3 & hold3 & bits3 & HE3 & F1 & F2 & F3 & F4 & F5 & F6 & F7).
        exists mode3, ci3, co3, hold3, bits3. split; [exact HE3|]. do 6 (split; [lia|]). exact F7.
      + intros z5 z19. apply evtF_done. exists mode, ci2, co2, hold2, bits2.
        split; [unfold at_exit; exists m2, z5, y7, y10, y11, y14, y15, z19, y24, y28, y29, y30, msg, fo2; split; [reflexivity| exact INV2]|].
        do 6 (split; [lia|]). left. reflexivity.
    - apply evtF_done. exists mode', ci2, co2, hold2, bits2. split; [exact HE|]. do 6 (split; [lia|]). right. exact MODE'.
  Qed.
End P.
End CANSEC1.
