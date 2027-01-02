(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: generated from lib/A/AB1m.v, with its module paths changed and startup_shape replaced by the shape that the certificate computation (cgif's checker check, run by the collector's Cert.v) returns on fuzz_ctrl's image, plan and hand-off states *)
(* Modified by Theorem Labs, 2026-11: re-ported from proofs/cgif/cgif_file_fuzzer/lib/A/AB1m.v at the revision (LPS 75d69e0079f9); module paths changed, YK06 added for [zero_random_draw], and the donor's plan-measurement figures replaced by this unit's own. *)
(* Modified by Theorem Labs, 2026-12: the certificate of projects/libreac/fuzz_ctrl/proofs/lib/A/AB1m.v of theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147 at the CONFIG_RSEQ flag false, copied from there as a lemma of its own, so that the two compile side by side. *)
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libreac.fuzz_ctrl.images Require Import Asan.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Reusable Require Import
YK11 YK15 YK18 YK00 YK04 YK05 YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Reusable Require Import
YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A Require Import AB12 AB1h AB1k.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A Require Import AB1p AB1l AB05 AB01r.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A Require Import AB1mb.
Lemma startup_cert_0 :
check TSEGS IT0 TFIB NX0G YA02.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z false) TFIB) (startup_plan_tfib_r (rseq_z false))
= COk startup_shape.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shape)). Qed.
