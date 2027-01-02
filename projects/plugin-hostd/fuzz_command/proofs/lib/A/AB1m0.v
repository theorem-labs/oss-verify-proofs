(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AB1m.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 as libreac/fuzz_boxreg's copy of this file was: the certificate is checked at each CONFIG_RSEQ flag over A/AB01r.v's computed hand-off states. *)
(* Modified by Theorem Labs, 2026-12: made from this harness's lib/A/AB1m.v: its startup_cert at CONFIG_RSEQ flag 0 (rseq_z false), by the same check. *)
(* Modified by Theorem Labs, 2026-12: startup_cert_0 is put together by AB1m0j.v from the certificates of its three arms, AB1m0a0.v to AB1m0a2.v, in place of one computation. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_command.images Require Import Asan.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import
YK11 YK15 YK18 YK00 YK04 YK05 YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import
YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require Import AB12 AB1h AB1k.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require Import AB1p AB1l AB05 AB01r.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require Import AB1md.
(* Each arm is a file of its own, so that the arms compile side by side. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require AB1m0a0 AB1m0a1 AB1m0a2 AB1m0j.
Lemma startup_cert_0 :
check TSEGS IT0 TFIB NX0G YA02.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z false) TFIB) (startup_plan_tfib_r (rseq_z false))
= COk startup_shape.
Proof. exact (AB1m0j.startup_cert_0_of_arms AB1m0a0.startup_cert_0_0 AB1m0a1.startup_cert_0_1 AB1m0a2.startup_cert_0_2). Qed.
