(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads AS/AsanNodesWJoin.v of
   asan_agrees_alloc_forced_only in place of the file of the same path in this library, which is deleted; each ASan
   library file has the code of the deleted file of the same path, apart from comments, line breaks and its Require
   sentences naming the ASan library's files of this group; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); its Require sentence no longer loads the start-up states that no
   proof used; it now imports asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept
   copies. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 3
   comments are reworded in the modules BothStartupCertC (2), BothStartupCertD (1); a new comment says what the modules
   hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCertC.v,
   sha256 8cd05544905e7cbcdd03ceacb7429bb63f479ab5cdf12065581efc3d6408ab00;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCertD.v,
   sha256 655bf0204d7c590f102b70b4a45e3a4cdd8b2872fc3cefbd1b7f5e9d8eeff6a8. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStates.v, SHA-256
   42ef585c4f7791c846a5b81e71878cd45fd4aac46c7f36405f3faef2b765cf40; without the part that only one build uses, which
   has a file of that build; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStates.v, SHA-256
   fca0ed6b0575d8d0f4b3365fc6a6ed16c5b3d57f6af0855f206e331b809de25a; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them BothStartupStates.<module>. What they
   hold:
   - that the check accepts a part of the start-up plan in the ASan+UBSan build: BothStartupCertC, BothStartupCertD. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  BothPlanTable.
From Ltac2 Require Ltac2 Constr Std Control.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanStartupStepsAndPlan AxSymExec3And3More AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas AsanInit
  AsanNodesLibEAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  BothStartupStatesAndPlan StartupPlanAndStartupPlan2 StartupHSBoth727.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general
  BothStartupStatesAndPlan_general.

Module BothStartupCertC.
(* BothStartupCertC: AS/AsanStartupCertC for the ASan+UBSan build, with StartupHSBoth727 in the place of
   StartupHSAsan727 *)
(* certificate C, for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit
  AsanNodesLibEAnd5More.AsanRenum.
Import BothStartupStatesAndPlan.BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartupStatesAndPlan.BothStartup StartupPlanAndStartupPlan2.StartupPlanBoth
  BothStartupStatesAndPlan_general.BothStartupCert
  BothStartupStatesAndPlan.BothStartupCert StartupHSBoth727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ITC : itab := mk_itab_ranges BSEGS startup_plan_both_ranges_B.
Lemma ITC_ok : itab_sound BSEGS ITC.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXC : nat := nx727 344.
Lemma NXC_ge : (NX0 <= NXC)%nat. Proof. vm_compute. lia. Qed.
(* the shape in the plans' own numbering and layout; startup_shapeC below moves it (AsanRenum.shape727, its e_atr8 cases
   too) *)
Definition startup_shapeC_r30 : shape := SCase (EVar 6) 10 (SCase e_atr8 17592186044384 (SHole 12) (SCase e_atr8 17592186044385 (SHole 12) (SCase e_atr8 17592186044386 (SHole 12) (SCase e_atr8 17592186044387 (SHole 12) (SCase e_atr8 17592186044388 (SHole 12) (SCase e_atr8 17592186044389 (SHole 12) (SCase e_atr8 17592186044390 (SHole 12) (SHole 12)))))))) (SCase e_atr8 17592186044384 (SHole 12) (SCase e_atr8 17592186044385 (SHole 12) (SCase e_atr8 17592186044386 (SHole 12) (SCase e_atr8 17592186044387 (SHole 12) (SCase e_atr8 17592186044388 (SHole 12) (SCase e_atr8 17592186044389 (SHole 12) (SCase e_atr8 17592186044390 (SHole 12) (SHole 12)))))))).
Definition startup_shapeC (r : Z) : shape := shape727 r startup_shapeC_r30.
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certC0 :
  check BSEGS ITC BOTH NXC AsanInit.LIMIT 0 (XNS BSEGS BOTH NXC AsanInit.LIMIT) XE0 XB0 (HS727C 0) KC0 BFUEL FUEL None (HS727B_11 0) (plan727 0 startup_plan_both_segB) = COk (startup_shapeC 0).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeC 0))). Time Qed.
Lemma startup_certC1 :
  check BSEGS ITC BOTH NXC AsanInit.LIMIT 1 (XNS BSEGS BOTH NXC AsanInit.LIMIT) XE0 XB0 (HS727C 1) KC0 BFUEL FUEL None (HS727B_11 1) (plan727 1 startup_plan_both_segB) = COk (startup_shapeC 1).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeC 1))). Time Qed.
Lemma startup_certC : forall b : bool,
  check BSEGS ITC BOTH NXC AsanInit.LIMIT (rseq_z b) (XNS BSEGS BOTH NXC AsanInit.LIMIT) XE0 XB0 (HS727C (rseq_z b)) KC0 BFUEL FUEL None (HS727B_11 (rseq_z b)) (plan727 (rseq_z b) startup_plan_both_segB) = COk (startup_shapeC (rseq_z b)).
Proof. ltac1:(intros [|]; [exact startup_certC1 | exact startup_certC0]). Qed.
End BothStartupCertC.

Module BothStartupCertD.
(* BothStartupCertD: AS/AsanStartupCertD for the ASan+UBSan build, with StartupHSBoth727 in the place of
   StartupHSAsan727 *)
(* certificate D, for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit
  AsanNodesLibEAnd5More.AsanRenum.
Import BothStartupStatesAndPlan.BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartupStatesAndPlan.BothStartup StartupPlanAndStartupPlan2.StartupPlanBoth
  BothStartupStatesAndPlan_general.BothStartupCert
  BothStartupStatesAndPlan.BothStartupCert StartupHSBoth727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ITD : itab := mk_itab_ranges BSEGS startup_plan_both_ranges_C.
Lemma ITD_ok : itab_sound BSEGS ITD.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXD : nat := nx727 394.
Lemma NXD_ge : (NX0 <= NXD)%nat. Proof. vm_compute. lia. Qed.
Definition startup_shapeD : shape := SCase (EVar 5) 524277 (SHole 0) (SHole 0).
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certD0 :
  check BSEGS ITD BOTH NXD AsanInit.LIMIT 0 (XNS BSEGS BOTH NXD AsanInit.LIMIT) XE0 XB0 (HS727D 0) KC0 BFUEL FUEL None (HS727C_12 0) (plan727 0 startup_plan_both_segC) = COk (startup_shapeD).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeD))). Time Qed.
Lemma startup_certD1 :
  check BSEGS ITD BOTH NXD AsanInit.LIMIT 1 (XNS BSEGS BOTH NXD AsanInit.LIMIT) XE0 XB0 (HS727D 1) KC0 BFUEL FUEL None (HS727C_12 1) (plan727 1 startup_plan_both_segC) = COk (startup_shapeD).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeD))). Time Qed.
Lemma startup_certD : forall b : bool,
  check BSEGS ITD BOTH NXD AsanInit.LIMIT (rseq_z b) (XNS BSEGS BOTH NXD AsanInit.LIMIT) XE0 XB0 (HS727D (rseq_z b)) KC0 BFUEL FUEL None (HS727C_12 (rseq_z b)) (plan727 (rseq_z b) startup_plan_both_segC) = COk (startup_shapeD).
Proof. ltac1:(intros [|]; [exact startup_certD1 | exact startup_certD0]). Qed.
End BothStartupCertD.
