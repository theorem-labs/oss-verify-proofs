(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from projects/cgif/cgif_file_fuzzer/proofs/lib/A/AB01.v, with its module paths changed; its 50 hand-off states generated from libreac/fuzz_disco's ASan build by a Theorem Labs lane's start-up collector. *)
(* Modified by Theorem Labs, 2026-11: the computations of this unit's A/AB01r.v at CONFIG_RSEQ flag 1 (A/AB01r0.v holds flag 0): the band join state and the hand-off states, collected arm by arm (A/AB01rb.v), each arm's in one run of the check; the layout of plugin-hostd/fuzz_command's A/AB01r0.v and A/AB01r1.v. *)
(* Modified by Theorem Labs, 2026-11: the definitions of this unit's A/AB01r.v (made for LPS 727298f3 from libreac/fuzz_boxreg's A/AB01r.v, with the plan's renumbering read from this unit's start-up probes), without its computations, and the arms of the plan's first case split after the band join, so that A/AB01r0.v and A/AB01r1.v collect the hand-off states of each arm, one file per CONFIG_RSEQ flag, the hand-off states collected in one run of the check; the layout of plugin-hostd/fuzz_command's A/AB01rb.v. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/A/AB01r1.v, CS_VIA_1 and JS_1, and from HSL_arms of lib/A/AB01rb.v, the arms of the first case split, which AB01r1a<k>.v collect. *)
(* The band join state of the start-up run at CONFIG_RSEQ flag 1, and the arms of its first case split. *)
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libreac.fuzz_disco.images Require Import Asan.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.A Require Import AB12 AB1h AB1l AB05.
Import ListNotations. Import AX2. Import APG.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.A Require Import AB01rb.
Open Scope Z_scope.
Definition CS_VIA_1 : acs := Eval vm_compute in cs_via 1.
Definition JS_1 : acs := Eval vm_compute in js_of 1 CS_VIA_1.
Definition ARMS_1 : list (acs * plan) := Eval vm_compute in
  match split_node cont with Some sp => split_arms 4 (cs_split 1 JS_1) sp | None => [] end.
