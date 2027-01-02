(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: regenerated for libreac/fuzz_disco's ASan+UBSan build: the 50 hand-off states collected by a Theorem Labs lane's start-up collector (both arms of every mmap node; pass 2, side B) on fuzz_disco.asan-ubsan, all at main 0x80b1c, formed by hsform.py hs with no fill; KImg and descriptor-array gates PASS, codeptr.py 0 findings, the redzone shadow and the bss cells equal to YF0m in all 50; the donor checker gives COk startup_shape on them *)
(* Modified by Theorem Labs, 2026-11: the computations of this unit's Reusable/YB01r.v at CONFIG_RSEQ flag 0 (Reusable/YB01r1.v holds flag 1): the band join state and the hand-off states, collected arm by arm (Reusable/YB01rb.v), each arm's in one run of the check; the layout of plugin-hostd/fuzz_command's A/AB01r0.v and A/AB01r1.v. *)
(* Modified by Theorem Labs, 2026-11: the definitions of this unit's Reusable/YB01r.v (made for LPS 727298f3 from libreac/fuzz_boxreg's B/AB01r.v, with the plan's renumbering read from this unit's start-up probes), without its computations, and the arms of the plan's first case split after the band join, so that Reusable/YB01r0.v and Reusable/YB01r1.v collect the hand-off states of each arm, one file per CONFIG_RSEQ flag, the hand-off states collected in one run of the check; the layout of plugin-hostd/fuzz_command's A/AB01rb.v. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/Reusable/YB01r0.v, CS_VIA_0 and JS_0, and from HSL_arms of lib/Reusable/YB01rb.v, the arms of the first case split, which YB01r0a<k>.v collect. *)
(* The band join state of the start-up run at CONFIG_RSEQ flag 0, and the arms of its first case split. *)
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libreac.fuzz_disco.images Require Import AsanUbsan.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YB12 YB1h YB1l YB05.
Import ListNotations. Import AX2. Import APG.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YB01rb.
Open Scope Z_scope.
Definition CS_VIA_0 : acs := Eval vm_compute in cs_via 0.
Definition JS_0 : acs := Eval vm_compute in js_of 0 CS_VIA_0.
Definition ARMS_0 : list (acs * plan) := Eval vm_compute in
  match split_node cont with Some sp => split_arms 4 (cs_split 0 JS_0) sp | None => [] end.
