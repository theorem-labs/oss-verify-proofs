(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*            (               )           , lps         , images v6: compress_roundtrip_full_fuzzer's A (asan)
   start-up certificate for BOTH CONFIG_RSEQ values, in the form AsanStartup's Section Startup takes it
   (startup_cert over asan_a_init (kb_rseq (in_kernel inp))). With r := kb_rseq (in_kernel inp), instantiate
   IT0 := IT0_r r (IT0_ok r), HS_asan := HS_asan_r r, startup_plan := startup_plan_r r, startup_shape :=
   startup_shape_r r, KC0 := KC0_r r, BFUEL := BFUEL_r r, FUEL := FUEL_r r, startup_cert := startup_cert r.
   The flag-true certificate is AsanStartupCertZ1 (plan StartupPlanAsanR1, states StartupHSAsanRz.HS_asan_t), the
   flag-false one AsanStartupCert (StartupPlanAsanR0, HS_asan_f); both are split into small pieces (P / Cut0 / CutS /
   CutL1..6 / Cut). Every per-flag parameter here is the certificate's own constant, so the statement below converts
   to each certificate's by iota only (no unfolding of a decode table or of check). The A twin of          's
   W5B/AS/AsanStartupCertRz (ab33baf5): the same text under W5B -> W5A but this header. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlanCore
  AsanOnly.W5A.AS.AsanPlan AsanOnly.W5A.AS.AsanPlanSound AsanOnly.W5A.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanStartup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanTablesA
  AsanOnly.W5A.AS.AsanPlanImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.AS.StartupPlanAsanR1
  AsanOnly.W5A.AS.StartupPlanAsanR0 AsanOnly.W5A.AS.StartupHSAsanRz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.AS.AsanStartupCertZ1
  AsanOnly.W5A.AS.AsanStartupCert.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition IT0_r (r : bool) : itab := if r then AsanStartupCertZ1.IT0 else AsanStartupCert.IT0.
Lemma IT0_ok : forall r : bool, itab_sound ASEGS (IT0_r r).
Proof. intros [|]; [exact AsanStartupCertZ1.IT0_ok | exact AsanStartupCert.IT0_ok]. Qed.
Definition KC0_r (r : bool) : nat := if r then AsanStartupCertZ1.KC0 else AsanStartupCert.KC0.
Definition BFUEL_r (r : bool) : nat := if r then AsanStartupCertZ1.BFUEL else AsanStartupCert.BFUEL.
Definition FUEL_r (r : bool) : nat := if r then AsanStartupCertZ1.FUEL else AsanStartupCert.FUEL.
Definition startup_shape_r (r : bool) : shape :=
  if r then AsanStartupCertZ1.startup_shape else AsanStartupCert.startup_shape.
Definition HS_asan_r (r : bool) : nat -> option acs :=
  if r then StartupHSAsanRz.HS_asan_t else StartupHSAsanRz.HS_asan_f.
Definition startup_plan_r (r : bool) : plan :=
  if r then StartupPlanAsanR1.startup_plan else StartupPlanAsanR0.startup_plan.

Lemma startup_cert : forall r : bool,
  check ASEGS (IT0_r r) ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS_asan_r r) (KC0_r r) (BFUEL_r r) (FUEL_r r) None
        (asan_a_init r) (startup_plan_r r) = COk (startup_shape_r r).
Proof.
  intros [|].
  - exact_no_check AsanStartupCertZ1.startup_cert.
  - exact_no_check AsanStartupCert.startup_cert.
Qed.

(* the names resolve to the round trip's: checked at build time *)
Check (eq_refl : ASEGS = W5A.AS.AsanPlanImages.ASEGS).
Check (eq_refl : ASAN_A = W5A.AS.AsanTablesA.ASAN_A).
Check (eq_refl : asan_a_init = W5A.AS.AsanTablesA.asan_a_init).
