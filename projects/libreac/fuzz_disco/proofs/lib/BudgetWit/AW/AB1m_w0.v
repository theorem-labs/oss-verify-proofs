(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AB1m.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: startup_cert is checked in parts that compile in parallel (Reusable/YB1mW.v, AB1mK.v, AB1mP.v, AB1mA.v, AB1mB.v, AB1mC.v, AB1mS.v); no statement changed. *)
(* Modified by Theorem Labs, 2026-11: made from A/AB1m.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the repair of the file it is made from merged in, with the twins' module names (suffix _w). *)
(* Modified by Theorem Labs, 2026-12: cut from lib/BudgetWit/AW/AB1m_w.v: its startup_cert at CONFIG_RSEQ flag 0 (rseq_z false), by the same check. *)
(* vm_cast_no_check skips only the check when the tactic runs; the kernel checks the cast by vm conversion at Qed,
   so this lemma is proved here. *)
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libreac.fuzz_disco.images Require Import Asan.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YK11 YK15.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import YK18_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YK00 YK04.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import YK05_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.Reusable Require Import YA01.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import YA0e_w YA0d_w YA0f_w YA02_w YA00_w YA0h_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.A Require Import AB12.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import AB1h_w AB1k_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import YB1j_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import AB1p_w AB1l_w.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import AB05_w AB01_w.

From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import AB01r_w.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.libreac.fuzz_disco.lib.BudgetWit.AW Require Import AB1m_wd.
Lemma startup_cert_0 :
check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z false) TFIB) (startup_plan_tfib_r (rseq_z false))
= COk startup_shape.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shape)). Qed.
