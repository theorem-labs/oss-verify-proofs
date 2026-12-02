(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
(* SPLIT: startup_cert is checked in pieces, AsanStartupCertCut*.v;
   its parameters are aliases of AsanStartupCertP's (the kernel converts an alias at once, but
   converting IT0's body against a copy unfolds mk_itab_ranges over the image). *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require AsanStartupCertP AsanStartupCertCut.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From Ltac2 Require Import Ltac2 Constr Std Control.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac2 cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).

Definition BFUEL : nat := AsanStartupCertP.BFUEL.
Definition KC0 : nat := AsanStartupCertP.KC0.
Definition FUEL : nat := AsanStartupCertP.FUEL.
Definition IT0 : itab := AsanStartupCertP.IT0.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.

Definition startup_shape : shape := AsanStartupCertP.startup_shape.

Lemma startup_cert0 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_asan727 0) KC0 BFUEL FUEL None (asan_a_init 0) (startup_plan727 0) = COk startup_shape.
Proof. ltac1:(exact_no_check AsanStartupCertCut.startup_cut_r0). Qed.
Lemma startup_cert1 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_asan727 1) KC0 BFUEL FUEL None (asan_a_init 1) (startup_plan727 1) = COk startup_shape.
Proof. ltac1:(exact_no_check AsanStartupCertCut.startup_cut_r1). Qed.
Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_asan727 (rseq_z b)) KC0 BFUEL FUEL None (asan_a_init (rseq_z b)) (startup_plan727 (rseq_z b)) = COk startup_shape.
Proof. ltac1:(intros [|]; [exact startup_cert1 | exact startup_cert0]). Qed.
