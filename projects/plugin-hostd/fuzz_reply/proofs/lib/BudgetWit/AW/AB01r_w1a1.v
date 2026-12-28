(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; the computations of this unit's A/AB01r.v at CONFIG_RSEQ flag 1 (A/AB01r0.v holds flag 0), with the hand-off states collected arm by arm (A/AB01rb.v), as plugin-hostd/fuzz_command's A/AB01r1.v; made from A/AB01r1.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w), its renumbering A/AB01rb.v's, read from the probes of the same binary's start-up run (the run at this limit is the same start-up code) and checked at both flags by the certificate BudgetWit/AW/AB1m_w.v. *)
(* Modified by Theorem Labs, 2026-12: made from this harness's lib/BudgetWit/AW/AB01r_w1.v: the hand-off states of arm 1 of HSL_arms at CONFIG_RSEQ flag 1. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import Asan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK11 YK0c YK09 YA01.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import YA0c_w YA02_w YA0h_w PlanRegen_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Import AB12.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import AB1h_w AB1k_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import YB1j_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import AB1l_w AB05_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import AB01r_wb.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.BudgetWit.AW Require Import AB01r_w1s.
Definition HSL_1_1 : list (nat * acs) := Eval vm_compute in
  match nth_error ARMS_1 1%nat with
  | Some ap => collect_handoffs1 60 (coll_from 1 None (fst ap) (snd ap)) []
  | None => [] end.
