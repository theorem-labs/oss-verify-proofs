(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
(* Generated: startup_cert is checked in pieces, BothStartupCertCut*.v;
   its parameters are aliases of BothStartupCertP's (the kernel converts an alias at once, but
   converting IT0's body against a copy unfolds mk_itab_ranges over the image). *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BothStartupCertP BothStartupCertCut.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From Ltac2 Require Import Ltac2 Constr Std Control.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BothStartupCert () := "C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APSDmk_itab_ranges_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB5ASEGSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?StartupPlanBothCstartup_plan_rangesK:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP4cres01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP5checkc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert3IT0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesB6ASAN_BC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP3NX0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit5LIMITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanStartup3XN0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanStartup3XE0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanStartup3XB0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth7HS_bothc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert3KC0c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert5BFUELc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert4FUELC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesB;asan_b_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?StartupPlanBoth<startup_planI:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP4cres00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert=startup_shapeI:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP7loopctx00".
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
Proof.
KReplay.run1 (kr_t_BothStartupCert ()) [] "p;2g0000j20Tg001ig003Q'0o". Qed.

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
