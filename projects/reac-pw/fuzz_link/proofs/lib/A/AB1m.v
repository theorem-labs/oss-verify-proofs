(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ-sized auxiliary vector; the start-up hand-off states computed in the build; the start-up nodes' CONFIG_RSEQ argument). *)
(* Modified by Theorem Labs, 2026-12: the start-up run is computed once for both memory limits ([run_cert]), by the fast
   checker of common/Reusable and over the table of AB01rb.v; [startup_cert] follows from it by
   common/Reusable/PlanLim.v. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.reac_pw.fuzz_link.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import
YK11 YK15 YK18 YK00 YK04 YK05 YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import
YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB12 AB1h AB1k.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB1p AB1l AB05 AB01r.
From OSSVerify.Common.Reusable Require EngineF PlanLim.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
Definition BFUEL : nat := 400000%nat.
Definition KC0 : nat := 0%nat.
Definition FUEL : nat := 3000%nat.
(* The table holds only the instructions that the run visits (AB01rb.v), not the whole text. *)
Definition IT0 : itab := ITS.
Lemma IT0_ok : itab_sound TSEGS IT0.
Proof. apply mk_itab_ranges_sound. Qed.
Definition hole_le_tfib (h1 h2 : nat) : bool := true.
Definition startup_shape : shape :=
(SCase (EVar 6) 10 (SAlt2 (SAlt2 (SHole 8) (SHole 9)) (SAlt2 (SHole 0) (SHole 1))) (SCase (EVar 6) 1802 (SAlt2 (SAlt2 (SHole 24) (SHole 25)) (SAlt2 (SHole 16) (SHole 17))) (SAlt2 (SHole 36) (SHole 32)))).
(* THE CERTIFICATE OVER A FREE CONFIG_RSEQ FLAG.  The flag is [kb_rseq] of the run's own
   kernel record, which [Run.valid_input] leaves free, so the plan term
   [init_acs_of_g (rseq_z rs) TFIB] is open; [destruct] on the free boolean gives two closed
   checks, one per flag.  The hand-off states, the band join state and the plan's variable
   renumbering are [AB01r]'s, computed from the run in the build (the recorded [AB01.HS_tfib]
   and [AB03.JS_tfib_band] were written against the released launch).  As
   reac-pw/fuzz_role's A/AB1m.v. *)
(* THE RUN.  The checker accepts at each limit above one at which it accepts (PlanLim.v), so the
   run is computed once, at the 16 GiB limit of BudgetWit/AW, and the certificates of both
   libraries come from it. *)
Definition LIM16 : Z := 0x400000000.
Lemma run_cert : forall rs : bool,
PlanLim.checkL TSEGS IT0 TFIB NX0G LIM16 (rseq_z rs) (EngineF.XNGL LIM16 TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z rs))
hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z rs) TFIB) (startup_plan_tfib_r (rseq_z rs))
= COk startup_shape.
Proof. intros rs. destruct rs; vm_cast_no_check (@eq_refl cres (COk startup_shape)). Qed.
Lemma startup_cert : forall rs : bool,
check TSEGS IT0 TFIB NX0G YA02.LIMIT (rseq_z rs) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z rs)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z rs) TFIB) (startup_plan_tfib_r (rseq_z rs))
= COk startup_shape.
Proof. intros rs. exact (PlanLim.cert_up YA02.LIMIT LIM16 ltac:(vm_compute; discriminate) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
_ _ (run_cert rs)). Qed.
