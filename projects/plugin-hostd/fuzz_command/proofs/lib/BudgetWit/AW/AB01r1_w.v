(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; made from this unit's A/AB01r1.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW): the computations at CONFIG_RSEQ flag 1 (BudgetWit/AW/AB01r0_w.v holds flag 0), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-12: CS_VIA_1, JS_1 and the first case split's arms moved to AB01r1_ws.v, and each arm's hand-off states to AB01r1_wa0.v to AB01r1_wa2.v; HSL_1 joins them in arm order, the value of HSL_arms 1 JS_1. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_command.images Require Import Asan.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK11 YK0c YK09 YA01.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YA0c_w YA02_w YA0h_w PlanRegen_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require Import AB12.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB1h_w AB1l_w AB05_w.
Import ListNotations.
Import AX2. Import APG.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB01rb_w.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Export AB01r1_ws.
(* Each arm's states are a file of their own, so that the arms compile side by side. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require AB01r1_wa0 AB01r1_wa1 AB01r1_wa2.
Definition HSL_1 : list (nat * acs) := Eval vm_compute in
  AB01r1_wa0.HSL_1_0 ++ AB01r1_wa1.HSL_1_1 ++ AB01r1_wa2.HSL_1_2.
