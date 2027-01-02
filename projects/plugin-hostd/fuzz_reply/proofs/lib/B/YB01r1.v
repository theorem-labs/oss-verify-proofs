(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of A/AB01r.v; the computations of this unit's B/YB01r.v at CONFIG_RSEQ flag 1 (B/YB01r0.v holds flag 0), with the hand-off states collected arm by arm (B/YB01rb.v), as plugin-hostd/fuzz_command's B/YB01r1.v. *)
(* Modified by Theorem Labs, 2026-12: CS_VIA_1, JS_1 and the first case split's arms moved to YB01r1s.v, and each arm's hand-off states to YB01r1a0.v to YB01r1a2.v; HSL_1 joins them in arm order, the value of HSL_arms 1 JS_1. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 1. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import AsanUbsan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB12 YB1h YB1k.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB1l YB05.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB01rb.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Export YB01r1s.
(* Each arm's states are a file of their own, so that the arms compile side by side. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require YB01r1a0 YB01r1a1 YB01r1a2.
Definition HSL_1 : list (nat * acs) := Eval vm_compute in
  YB01r1a0.HSL_1_0 ++ YB01r1a1.HSL_1_1 ++ YB01r1a2.HSL_1_2.
