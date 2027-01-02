(* SPDX-License-Identifier: MIT *)
(* The target-limit twin of AsanStartupCertNA (stages A, B and D) on the launch block, for both CONFIG_RSEQ values: the same
   check over the same computed hole states (AsanHSChains) and decode tables, at LIMIT_T = target_alloc_limit, stated in the
   form AsanBootT.seg_soundT consumes (check over ASEGS, XNS ASEGS ASAN nx LIMIT_T, AsanStartup.XE0 / XB0, the fuels of AHS.chk).
   The shapes are the source certificates' (AsanStartupCertNA). Each certificate is taken from its part (AsanStartupCertNATATf ..
   AsanStartupCertNATDTt), each a piece-checked run joined to its shape. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlanAsan AsanHoleStates AsanHSChains AsanStartupCertNA AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNATATf AsanStartupCertNATATt AsanStartupCertNATBTf AsanStartupCertNATBTt AsanStartupCertNATDTf AsanStartupCertNATDTt.
Lemma certAT_f : check ASEGS AHS.IT0n ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA false) 0 400048 3000 None (asan_init false) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNATATf.certAT_f. Qed.
Lemma certAT_t : check ASEGS AHS.IT0n ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA true) 0 400048 3000 None (asan_init true) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNATATt.certAT_t. Qed.
Lemma certAT : forall r : bool,
  check ASEGS AHS.IT0n ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSA r) 0 400048 3000 None (asan_init r) startup_plan = COk shapeA.
Proof. intros [|]; [exact certAT_t | exact certAT_f]. Qed.

Lemma certBT_f : check ASEGS AHS.ITBn ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB false) 0 400048 3000 None (AHC.stB false) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNATBTf.certBT_f. Qed.
Lemma certBT_t : check ASEGS AHS.ITBn ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB true) 0 400048 3000 None (AHC.stB true) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNATBTt.certBT_t. Qed.
Lemma certBT : forall r : bool,
  check ASEGS AHS.ITBn ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSB r) 0 400048 3000 None (AHC.stB r) startup_plan_segA = COk shapeB.
Proof. intros [|]; [exact certBT_t | exact certBT_f]. Qed.

Lemma certDT_f : check ASEGS AHS.ITDn ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD false) 0 400048 3000 None (AHC.stD false) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNATDTf.certDT_f. Qed.
Lemma certDT_t : check ASEGS AHS.ITDn ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD true) 0 400048 3000 None (AHC.stD true) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNATDTt.certDT_t. Qed.
Lemma certDT : forall r : bool,
  check ASEGS AHS.ITDn ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSD r) 0 400048 3000 None (AHC.stD r) startup_plan_segC = COk shapeD.
Proof. intros [|]; [exact certDT_t | exact certDT_f]. Qed.
