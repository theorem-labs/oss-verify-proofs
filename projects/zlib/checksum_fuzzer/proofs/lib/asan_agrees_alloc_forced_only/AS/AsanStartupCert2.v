(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require sentence no longer loads the start-up states that no proof used; it now imports
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept copies. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* AS/AsanStartupCert2: [check] accepts part 5 of the 5 parts of the start-up plan, which AS/AsanBoot.v joins *)
(* certificate 2 (the hand-off to the main body), for both rseq values (r = 0 / 1). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanStartupStepsAndPlan.
Import AsanStartupStepsAndPlan.AsanNodesMmA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AxSymExec3 AsanPlanCore
  AsanPlan AsanStartupPlanAndTraceLemmas AsanStartupStatesAndPlan AsanInit StartupPlanAsan StartupPlan2Asan
  StartupHS2Asan AsanRenum StartupHSAsan727.
Import AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound
  AsanStartupStatesAndPlan.AsanPlanImages AsanInit AsanStartupStepsAndPlan.AsanNodesWJoin
  AsanStartupStatesAndPlan.AsanStartup StartupPlanAsan StartupPlan2Asan StartupHS2Asan
  AsanStartupStatesAndPlan.AsanStartupCert AsanRenum StartupHSAsan727.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition IT2 : itab := mk_itab_ranges ASEGS startup2_plan_ranges.
Lemma IT2_ok : itab_sound ASEGS IT2.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXS2 : nat := nx727 453.
Lemma NXS2_ge : (NX0 <= NXS2)%nat. Proof. vm_compute. lia. Qed.
Definition startup2_shape_r30 : shape := SCase (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030 (SHole 1) (SHole 2).
Definition startup2_shape (r : Z) : shape := shape727 r startup2_shape_r30.
From Ltac2 Require Import Ltac2 Constr Std Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup2_cert0 :
  check ASEGS IT2 ASAN NXS2 AsanInit.LIMIT 0 (XNS ASEGS ASAN NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 0) KC0 BFUEL FUEL None (HS727D_0 0) (plan727 0 startup2_plan) = COk (startup2_shape 0).
Proof. Time (vm_cert_refl constr:(COk (startup2_shape 0))). Time Qed.
Lemma startup2_cert1 :
  check ASEGS IT2 ASAN NXS2 AsanInit.LIMIT 1 (XNS ASEGS ASAN NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 1) KC0 BFUEL FUEL None (HS727D_0 1) (plan727 1 startup2_plan) = COk (startup2_shape 1).
Proof. Time (vm_cert_refl constr:(COk (startup2_shape 1))). Time Qed.
Lemma startup2_cert : forall b : bool,
  check ASEGS IT2 ASAN NXS2 AsanInit.LIMIT (rseq_z b) (XNS ASEGS ASAN NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 (rseq_z b)) KC0 BFUEL FUEL None (HS727D_0 (rseq_z b)) (plan727 (rseq_z b) startup2_plan) = COk (startup2_shape (rseq_z b)).
Proof. ltac1:(intros [|]; [exact startup2_cert1 | exact startup2_cert0]). Qed.
