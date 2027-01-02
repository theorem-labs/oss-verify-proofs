(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require BothStartupCertP BothStartupCertCut.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From Ltac2 Require Import Ltac2 Constr Std Control.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac2 cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).

Definition BFUEL : nat := BothStartupCertP.BFUEL.
Definition KC0 : nat := BothStartupCertP.KC0.
Definition FUEL : nat := BothStartupCertP.FUEL.
Definition IT0 : itab := BothStartupCertP.IT0.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.

Definition startup_shape : shape := BothStartupCertP.startup_shape.

Lemma startup_cert0 :
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL FUEL None (asan_b_init 0) (startup_plan727 0) = COk startup_shape.
Proof. ltac1:(exact_no_check BothStartupCertCut.startup_cut_r0). Qed.
Lemma startup_cert1 :
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL FUEL None (asan_b_init 1) (startup_plan727 1) = COk startup_shape.
Proof. ltac1:(exact_no_check BothStartupCertCut.startup_cut_r1). Qed.
Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_both727 (rseq_z b)) KC0 BFUEL FUEL None (asan_b_init (rseq_z b)) (startup_plan727 (rseq_z b)) = COk startup_shape.
Proof. ltac1:(intros [|]; [exact startup_cert1 | exact startup_cert0]). Qed.
