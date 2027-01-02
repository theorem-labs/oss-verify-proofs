(* SPDX-License-Identifier: MIT *)
(* AS/BothStartupCert in the c0dd
   (727) form: one certificate per rseq value (r = 0 / 1) over startup_plan727 and HS_both727, the statements of
   compress's 727 text for the gzio both image. UNSPLIT: each certificate is one VM cast over check (the
   check is not cut into pieces). Parameters from BothStartupCertP (P's: KC0 0, BFUEL 400000,
   FUEL 3000, IT0 over startup_plan_ranges). *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require BothStartupCertP.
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
Proof. ltac1:(apply APS.mk_itab_ranges_sound). Qed.

Definition startup_shape : shape := BothStartupCertP.startup_shape.

Lemma startup_cert0 :
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL FUEL None (asan_b_init 0) (startup_plan727 0) = COk startup_shape.
Proof. cert_refl '(COk startup_shape). Qed.
Lemma startup_cert1 :
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL FUEL None (asan_b_init 1) (startup_plan727 1) = COk startup_shape.
Proof. cert_refl '(COk startup_shape). Qed.
Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_both727 (rseq_z b)) KC0 BFUEL FUEL None (asan_b_init (rseq_z b)) (startup_plan727 (rseq_z b)) = COk startup_shape.
Proof. ltac1:(intros [|]; [exact startup_cert1 | exact startup_cert0]). Qed.
