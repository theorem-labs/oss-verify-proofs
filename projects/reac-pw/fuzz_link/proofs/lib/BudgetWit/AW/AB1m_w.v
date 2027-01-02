(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-11: made from A/AB1m.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ-sized auxiliary vector; the start-up hand-off states computed in the build; the start-up nodes' CONFIG_RSEQ argument). *)
(* Modified by Theorem Labs, 2026-12: [startup_cert] follows from A/AB1m.v's [run_cert] by
   common/BudgetWit/AW/PlanTw_w.v, without a run of its own. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.reac_pw.fuzz_link.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK11 YK15.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YK18_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK00 YK04.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YK05_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YA01.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YA0e_w YA0d_w YA0f_w YA02_w YA00_w YA0h_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB12.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import AB1h_w AB1k_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YB1j_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import AB1p_w AB1l_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import AB05_w AB01r_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require AB1m.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
Definition BFUEL : nat := 400000%nat.
Definition KC0 : nat := 0%nat.
Definition FUEL : nat := 3000%nat.
Definition IT0 : itab := AB1m.IT0.
Lemma IT0_ok : itab_sound TSEGS IT0.
Proof. apply mk_itab_ranges_sound. Qed.
Definition hole_le_tfib (h1 h2 : nat) : bool := true.
Definition startup_shape : shape :=
(SCase (EVar 6) 10 (SAlt2 (SAlt2 (SHole 8) (SHole 9)) (SAlt2 (SHole 0) (SHole 1))) (SCase (EVar 6) 1802 (SAlt2 (SAlt2 (SHole 24) (SHole 25)) (SAlt2 (SHole 16) (SHole 17))) (SAlt2 (SHole 36) (SHole 32)))).
(* THE CERTIFICATE OVER A FREE CONFIG_RSEQ FLAG.  The flag is [kb_rseq] of the run's own
   kernel record, which [Run.valid_input] leaves free.  The run stands in A/AB1m.v ([run_cert]), at
   this library's limit and for both flags.  Here nothing is run: the two computations, one per
   flag, only show that this library's plan is A/'s plan written in this library's plan type
   ([PlanTw_w.T]), and [PlanTw_w.check_twin] then turns [run_cert] into this certificate. *)
Lemma startup_cert : forall rs : bool,
check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z rs) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z rs)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z rs) TFIB) (startup_plan_tfib_r (rseq_z rs))
= COk startup_shape.
Proof.
intros rs. assert (E : startup_plan_tfib_r (rseq_z rs) = PlanTw_w.T (AB01r.startup_plan_tfib_r (rseq_z rs))) by
(destruct rs; vm_compute; reflexivity).
rewrite E. exact (PlanTw_w.check_twin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (AB1m.run_cert rs)).
Qed.
