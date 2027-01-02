(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require sentence no longer loads the start-up states that no proof used; it now imports
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept copies. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* AS/AsanStartupCertB: [check] accepts part 2 of the 5 parts of the start-up plan, which AS/AsanBoot.v joins *)
(* certificate B, for both rseq values (r = 0 / 1). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanStartupStepsAndPlan.
Import AsanStartupStepsAndPlan.AsanNodesMmA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AxSymExec3 AsanPlanCore
  AsanPlan AsanStartupPlanAndTraceLemmas AsanStartupStatesAndPlan AsanInit StartupPlanAsan AsanRenum StartupHSAsan727.
Import AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound
  AsanStartupStatesAndPlan.AsanPlanImages AsanInit AsanStartupStepsAndPlan.AsanNodesWJoin
  AsanStartupStatesAndPlan.AsanStartup StartupPlanAsan AsanStartupStatesAndPlan.AsanStartupCert AsanRenum
  StartupHSAsan727.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ITB : itab := mk_itab_ranges ASEGS startup_plan_ranges_A.
Lemma ITB_ok : itab_sound ASEGS ITB.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXB : nat := nx727 207.
Lemma NXB_ge : (NX0 <= NXB)%nat. Proof. vm_compute. lia. Qed.
Definition startup_shapeB : shape := SHole 11.
From Ltac2 Require Import Ltac2 Constr Std Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certB0 :
  check ASEGS ITB ASAN NXB AsanInit.LIMIT 0 (XNS ASEGS ASAN NXB AsanInit.LIMIT) XE0 XB0 (HS727B 0) KC0 BFUEL FUEL None (HS727A_10 0) (plan727 0 startup_plan_segA) = COk (startup_shapeB).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeB))). Time Qed.
Lemma startup_certB1 :
  check ASEGS ITB ASAN NXB AsanInit.LIMIT 1 (XNS ASEGS ASAN NXB AsanInit.LIMIT) XE0 XB0 (HS727B 1) KC0 BFUEL FUEL None (HS727A_10 1) (plan727 1 startup_plan_segA) = COk (startup_shapeB).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeB))). Time Qed.
Lemma startup_certB : forall b : bool,
  check ASEGS ITB ASAN NXB AsanInit.LIMIT (rseq_z b) (XNS ASEGS ASAN NXB AsanInit.LIMIT) XE0 XB0 (HS727B (rseq_z b)) KC0 BFUEL FUEL None (HS727A_10 (rseq_z b)) (plan727 (rseq_z b) startup_plan_segA) = COk (startup_shapeB).
Proof. ltac1:(intros [|]; [exact startup_certB1 | exact startup_certB0]). Qed.
