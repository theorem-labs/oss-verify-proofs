(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: generated for libdiginet/fuzz_transport image B (asan-ubsan) from its own collector run (pass 2, pass2.B.log (sha256 32c44072a43b; internal record): 220 leaves = 50 hand-offs at main 0x80e00 + 168 spins + 2 merges, 0 failure leaves) on the pinned fuzz_transport.asan-ubsan (sha256 41113a03c82fde8282db830ab5f4fbe376e392a38d22670b8cb8c9f02969ece4); the donor file's form, this image's states. *)
(* Modified by Theorem Labs, 2026-11: made from libreac/fuzz_decode's B/YB01r.v (itself made from libreac/fuzz_boxreg's B/AB01r.v) for libdiginet/fuzz_transport's image-B library (lib/B, YB names), in place of the recorded hand-off states of YB01.v and the recorded join state of YB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v, the plan's variables renumbered by a map read from this unit's probes; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/B/YB01r.v at theorem-labs/oss-verify-proofs commit
   1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its values at the CONFIG_RSEQ flag 0, unchanged, in a file of their
   own, so that the two flags compile side by side. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 0. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libdiginet.fuzz_transport.images Require Import AsanUbsan.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import
YK11 YK0c YK09 YA01 YA0c YA02 YA0h PlanRegen.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B Require Import YB12 YB1h YB1l YB05.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.B Require Import YB01rb.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
Definition CS_VIA_0 : acs := Eval vm_compute in cs_via 0.
Definition JS_0 : acs := Eval vm_compute in js_of 0 CS_VIA_0.
Definition HSL_0 : list (nat * acs) := Eval vm_compute in HSL 0 JS_0.
