(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require sentence no longer loads the start-up states that no proof used; it now imports
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept copies. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCertD.v, SHA-256
   0dd66de42994c1c1570de9facf5a7a42396677cada3226a7cab9aa4e66682fdf; without the part that only one build uses, which
   has a file of that build; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCertD.v, SHA-256
   6f2088a67654d362f1dcbc4762d2b1cfc91d71463287bc836ed5ded808b53a35; with the module paths of this target. *)
(* AS/AsanStartupCertD: [check] accepts part 4 of the 5 parts of the start-up plan, which AS/AsanBoot.v joins *)
(* certificate D, for both rseq values (r = 0 / 1). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  AsanPlanTable.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanStartupStepsAndPlan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
  AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas AsanStartupStatesAndPlan AsanInit StartupPlanAndStartupPlan2
  AsanNodesLibEAnd5More StartupHSAsan727.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothStartupStatesAndPlan_general.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound
  AsanStartupStatesAndPlan.AsanPlanImages AsanInit AsanStartupStepsAndPlan.AsanNodesWJoin
  AsanStartupStatesAndPlan.AsanStartup StartupPlanAndStartupPlan2.StartupPlanAsan
    BothStartupStatesAndPlan_general.BothStartupCert
  AsanStartupStatesAndPlan.AsanStartupCert AsanNodesLibEAnd5More.AsanRenum
  StartupHSAsan727.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ITD : itab := mk_itab_ranges ASEGS startup_plan_ranges_C.
Lemma ITD_ok : itab_sound ASEGS ITD.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXD : nat := nx727 394.
Lemma NXD_ge : (NX0 <= NXD)%nat. Proof. vm_compute. lia. Qed.
Definition startup_shapeD : shape := SCase (EVar 5) 524277 (SHole 0) (SHole 0).
From Ltac2 Require Import Ltac2 Constr Std Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certD0 :
  check ASEGS ITD ASAN NXD AsanInit.LIMIT 0 (XNS ASEGS ASAN NXD AsanInit.LIMIT) XE0 XB0 (HS727D 0) KC0 BFUEL FUEL None (HS727C_12 0) (plan727 0 startup_plan_segC) = COk (startup_shapeD).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeD))). Time Qed.
Lemma startup_certD1 :
  check ASEGS ITD ASAN NXD AsanInit.LIMIT 1 (XNS ASEGS ASAN NXD AsanInit.LIMIT) XE0 XB0 (HS727D 1) KC0 BFUEL FUEL None (HS727C_12 1) (plan727 1 startup_plan_segC) = COk (startup_shapeD).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeD))). Time Qed.
Lemma startup_certD : forall b : bool,
  check ASEGS ITD ASAN NXD AsanInit.LIMIT (rseq_z b) (XNS ASEGS ASAN NXD AsanInit.LIMIT) XE0 XB0 (HS727D (rseq_z b)) KC0 BFUEL FUEL None (HS727C_12 (rseq_z b)) (plan727 (rseq_z b) startup_plan_segC) = COk (startup_shapeD).
Proof. ltac1:(intros [|]; [exact startup_certD1 | exact startup_certD0]). Qed.
