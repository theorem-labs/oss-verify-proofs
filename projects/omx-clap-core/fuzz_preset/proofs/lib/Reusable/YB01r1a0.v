(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of A/AB01r.v; the computations of this unit's Reusable/YB01r.v at CONFIG_RSEQ flag 1 (Reusable/YB01r0.v holds flag 0), with the hand-off states collected arm by arm (Reusable/YB01rb.v), as plugin-hostd/fuzz_command's A/AB01r1.v does; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/Reusable/YB01r1.v: the hand-off states of arm 0 of HSL_arms at CONFIG_RSEQ flag 1. *)
(* The hand-off states of arm 0 of the start-up run at CONFIG_RSEQ flag 1. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.omx_clap_core.fuzz_preset.images Require Import AsanUbsan.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB12 YB1h YB1l YB05.
Import ListNotations.
Import AX2. Import APG.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB01rb.
Open Scope Z_scope.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB01r1s.
Definition HSL_1_0 : list (nat * acs) := Eval vm_compute in
  match nth_error ARMS_1 0%nat with
  | Some ap => collect_handoffs1 60 (coll_from 1 None (fst ap) (snd ap)) []
  | None => [] end.
