(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfBKit.v, SHA-256
   32264bc9fb6a3f8578132b4c8b68b70572c2b7b26594d93c4a6761dbda4895b2; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfBKit.v, SHA-256
   d60792f8543df56ed4880a4a5f9085072d995288e2e5dea32eb7f85cf9d10a82; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells.
Import MemAnd3More.Mem Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  Arr.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
Import StepFAndExecF.ExecF Shadow StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import ItAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  IfB_baseAndIfB_wdefs.
Import U2BObj IfB_baseAndIfB_wdefs.IfB_base.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac open_fctx CX :=
  let CX' := fresh "CXc" in pose proof CX as CX'; unfold if_ctx in CX'; cbv zeta in CX';
  let G1 := fresh "G1" in let G2 := fresh "G2" in let G3 := fresh "G3" in let G4 := fresh "G4" in let G5 := fresh "G5" in
  and_elim CX' 5%nat; intros G1 G2 G3 G4 G5;
  and_elim G1 18%nat; intros Z8 S16 OB8 D8 Z0 ZL S0 SL D1 DL OB0 OBL LOC LOS SPT ZSD ZOD SOD;
  and_elim G2 9%nat; intros NR OSZ LB DB BO0 WH WN WSZ WNX;
  and_elim G3 10%nat; intros RFRM RZ RSZ RS RSS RD RSD ROB RSOB RI;
  and_elim G4 6%nat; intros SHZ SHS SHO DJZ DJS DJO;
  and_elim G5 13%nat; intros TABL TABD;
  let TLX := fresh "TLX" in
  and_elim TABL 9%nat; intros TLB TL4 TL0 TLN0 TLHI RTL TLR DJTL TLX; destruct TLX as (sl1 & sl2 & TLX);
  and_elim TLX 5%nat; intros SHTL RSTL DJSTL TLS1 TLS2;
  let TDX := fresh "TDX" in
  and_elim TABD 9%nat; intros TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD TDX; destruct TDX as (sd1 & sd2 & TDX);
  and_elim TDX 5%nat; intros SHTD RSTD DJSTD TDS1 TDS2;
  intros TOKL TOKD PAYB PAYR PAYN UNP DJD DJP SANE FWR WIN;
  unfold ifW in DJZ, DJS, DJO, DJTL, DJSTL, DJTD, DJSTD, DJD, DJP;
  rewrite !Z.shiftr_div_pow2 in TLS1, TLS2, TDS1, TDS2 by lia; change (2 ^ 3) with 8 in TLS1, TLS2, TDS1, TDS2.
Ltac open_finv H :=
  destruct H as (MI & MU & WM & FRM & STRM & SSC & OUT & FOR);
  unfold ifW in MU; unfold if_frm, if_locals in FRM; unfold if_sc, strm_cells in STRM; unfold if_ic, istate_cells in SSC.
Ltac close_finv := unfold if_inv, ifW, if_frm, if_locals, if_sc, strm_cells, if_ic, istate_cells; do 7 (split; [eassumption|]); eassumption.

Ltac acc_hint_var :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr ?a 3 + 2147450880), ?n) =>
      let nz := eval cbv in (Z.of_nat n) in
      match goal with
      | H : rng RNG ?lo ?len |- _ =>
          is_var lo;
          apply (rng_acc_litZ RNG lo len (Z.shiftr a 3 + 2147450880) n nz H (@eq_refl Z nz)); [first [exact (Z.le_refl 1) | lia]| sh_lia]
      end
  end.
