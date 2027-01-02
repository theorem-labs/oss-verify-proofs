(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; made from this unit's A/AB01r1.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW): the computations at CONFIG_RSEQ flag 1 (BudgetWit/AW/AB01r0_w.v holds flag 0), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-12: made from this harness's lib/BudgetWit/AW/AB01r1_w.v: its imports, CS_VIA_1 and JS_1, and the arms of the first case split that HSL_arms runs over, which AB01r1_wa<k>.v collect. *)
(* Modified by Theorem Labs, 2026-12: the case split with its arms replaced by markers (SPM_1) and the arms' paths (SPATH_1), computed with ARMS_1 in one run, for AB1m_wP1.v; the code from SPLIT_1 to SPATH_1 is taken from another project's file (its SHA-256 is at end of file), with a module name changed. *)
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
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YB1mX_w.
Import ListNotations.
Import AX2. Import APG.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB01rb_w.
Open Scope Z_scope.
Definition CS_VIA_1 : acs := Eval vm_compute in cs_via 1.
Definition JS_1 : acs := Eval vm_compute in js_of 1 CS_VIA_1.
(* the arms, and the case split with each arm replaced by a marker (BudgetWit/AW/YB1mX_w.v split_mark) with the path of its
   shape, from one run up to the split *)
Definition SPLIT_1 : list (acs * plan) * (plan * list (list nat)) := Eval vm_compute in
  match split_node cont with
  | Some sp =>
    let cs := cs_split 1 JS_1 in
    (split_arms 4 cs sp, match YB1mX_w.split_mark NX0G 4 cs sp YB1mX_w.MARK0 [] with (q, (_, l)) => (q, l) end)
  | None => ([], (PContra, []))
  end.
Definition ARMS_1 : list (acs * plan) := fst SPLIT_1.
Definition SPM_1 : plan := fst (snd SPLIT_1).
Definition SPATH_1 : list (list nat) := snd (snd SPLIT_1).
(* SHA-256 of the other project's file named above: 7960e544b4f7401ae916e1fa379a71e51650a28b9c3eda51e6383d17ce3e7615 *)
