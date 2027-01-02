(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; made from this unit's A/AB01r0.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW): the computations at CONFIG_RSEQ flag 0 (BudgetWit/AW/AB01r1_w.v holds flag 1), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-12: made from this harness's lib/BudgetWit/AW/AB01r0_w.v: its imports, CS_VIA_0 and JS_0, and the arms of the first case split that HSL_arms runs over, which AB01r0_wa<k>.v collect. *)
(* Modified by Theorem Labs, 2026-12: the case split with its arms replaced by markers (SPM_0) and the arms' paths (SPATH_0), computed with ARMS_0 in one run, for AB1m_wP0.v; the code from SPLIT_0 to SPATH_0 is taken from another project's file (its SHA-256 is at end of file), with a module name changed. *)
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
Definition CS_VIA_0 : acs := Eval vm_compute in cs_via 0.
Definition JS_0 : acs := Eval vm_compute in js_of 0 CS_VIA_0.
(* the arms, and the case split with each arm replaced by a marker (BudgetWit/AW/YB1mX_w.v split_mark) with the path of its
   shape, from one run up to the split *)
Definition SPLIT_0 : list (acs * plan) * (plan * list (list nat)) := Eval vm_compute in
  match split_node cont with
  | Some sp =>
    let cs := cs_split 0 JS_0 in
    (split_arms 4 cs sp, match YB1mX_w.split_mark NX0G 4 cs sp YB1mX_w.MARK0 [] with (q, (_, l)) => (q, l) end)
  | None => ([], (PContra, []))
  end.
Definition ARMS_0 : list (acs * plan) := fst SPLIT_0.
Definition SPM_0 : plan := fst (snd SPLIT_0).
Definition SPATH_0 : list (list nat) := snd (snd SPLIT_0).
(* SHA-256 of the other project's file named above: 07950d976a304de0da53a99a8119c9737e11c95d662687ab1795c1e8f168da89 *)
