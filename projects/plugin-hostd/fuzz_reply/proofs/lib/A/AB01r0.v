(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; the computations of this unit's A/AB01r.v at CONFIG_RSEQ flag 0 (A/AB01r1.v holds flag 1), with the hand-off states collected arm by arm (A/AB01rb.v), as plugin-hostd/fuzz_command's A/AB01r0.v. *)
(* Modified by Theorem Labs, 2026-12: CS_VIA_0, JS_0 and the first case split's arms moved to AB01r0s.v, and each arm's hand-off states to AB01r0a0.v to AB01r0a2.v; HSL_0 joins them in arm order, the value of HSL_arms 0 JS_0. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 0. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import Asan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Import AB12 AB1h AB1k.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Import AB1l AB05.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Import AB01rb.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Export AB01r0s.
(* Each arm's states are a file of their own, so that the arms compile side by side. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require AB01r0a0 AB01r0a1 AB01r0a2.
Definition HSL_0 : list (nat * acs) := Eval vm_compute in
  AB01r0a0.HSL_0_0 ++ AB01r0a1.HSL_0_1 ++ AB01r0a2.HSL_0_2.
