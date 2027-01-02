(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require sentence no longer loads the start-up states that no proof used; it now imports
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept copies. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCertC.v, SHA-256
   79705cb1ed20e863bc74f195fdaaa01162ad8e777b8a6afc036f7d5428408713; without the part that only one build uses, which
   has a file of that build; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCertC.v, SHA-256
   cd3ac2f14e7192996ca8b3e8263a4e5280eebbf4b5f90f44b926a4ea84352df7; with the module paths of this target. *)
(* AS/AsanStartupCertC: [check] accepts part 3 of the 5 parts of the start-up plan, which AS/AsanBoot.v joins *)
(* certificate C, for both rseq values (r = 0 / 1). *)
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
Definition ITC : itab := mk_itab_ranges ASEGS startup_plan_ranges_B.
Lemma ITC_ok : itab_sound ASEGS ITC.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXC : nat := nx727 344.
Lemma NXC_ge : (NX0 <= NXC)%nat. Proof. vm_compute. lia. Qed.
(* the shape in the plans' own numbering and layout; startup_shapeC below moves it (AsanRenum.shape727, its e_atr8 cases
   too) *)
Definition startup_shapeC_r30 : shape := SCase (EVar 6) 10 (SCase e_atr8 17592186044384 (SHole 12) (SCase e_atr8 17592186044385 (SHole 12) (SCase e_atr8 17592186044386 (SHole 12) (SCase e_atr8 17592186044387 (SHole 12) (SCase e_atr8 17592186044388 (SHole 12) (SCase e_atr8 17592186044389 (SHole 12) (SCase e_atr8 17592186044390 (SHole 12) (SHole 12)))))))) (SCase e_atr8 17592186044384 (SHole 12) (SCase e_atr8 17592186044385 (SHole 12) (SCase e_atr8 17592186044386 (SHole 12) (SCase e_atr8 17592186044387 (SHole 12) (SCase e_atr8 17592186044388 (SHole 12) (SCase e_atr8 17592186044389 (SHole 12) (SCase e_atr8 17592186044390 (SHole 12) (SHole 12)))))))).
Definition startup_shapeC (r : Z) : shape := shape727 r startup_shapeC_r30.
From Ltac2 Require Import Ltac2 Constr Std Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certC0 :
  check ASEGS ITC ASAN NXC AsanInit.LIMIT 0 (XNS ASEGS ASAN NXC AsanInit.LIMIT) XE0 XB0 (HS727C 0) KC0 BFUEL FUEL None (HS727B_11 0) (plan727 0 startup_plan_segB) = COk (startup_shapeC 0).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeC 0))). Time Qed.
Lemma startup_certC1 :
  check ASEGS ITC ASAN NXC AsanInit.LIMIT 1 (XNS ASEGS ASAN NXC AsanInit.LIMIT) XE0 XB0 (HS727C 1) KC0 BFUEL FUEL None (HS727B_11 1) (plan727 1 startup_plan_segB) = COk (startup_shapeC 1).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeC 1))). Time Qed.
Lemma startup_certC : forall b : bool,
  check ASEGS ITC ASAN NXC AsanInit.LIMIT (rseq_z b) (XNS ASEGS ASAN NXC AsanInit.LIMIT) XE0 XB0 (HS727C (rseq_z b)) KC0 BFUEL FUEL None (HS727B_11 (rseq_z b)) (plan727 (rseq_z b) startup_plan_segB) = COk (startup_shapeC (rseq_z b)).
Proof. ltac1:(intros [|]; [exact startup_certC1 | exact startup_certC0]). Qed.
