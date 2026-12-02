(* SPDX-License-Identifier: MIT *)
(* The target-limit twin of AsanStartupCertNC (stage C) on the launch block, for both CONFIG_RSEQ values: the same check
   over the same computed hole states (AsanHSChains) at LIMIT_T = target_alloc_limit, in the form AsanBootT.seg_soundT
   consumes. The shape is AsanStartupCertNC.shapeC (imported, not computed again). Each run is checked piece by piece in
   AsanStartupCertNCTf / AsanStartupCertNCTt; here each certificate is that run joined to shapeC. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlanAsan AsanHoleStates AsanHSChains AsanStartupCertNC AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNCTf AsanStartupCertNCTt.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma certCT_f : check ASEGS AHS.ITCn ASAN 344 LIMIT_T (XNS ASEGS ASAN 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC false) 0 400048 3000 None (AHC.stC false) startup_plan_segB = COk shapeC.
Proof. refine (eq_trans AsanStartupCertNCTf.certT_f _). vm_cast_no_check (@eq_refl cres (COk shapeC)). Qed.
Lemma certCT_t : check ASEGS AHS.ITCn ASAN 344 LIMIT_T (XNS ASEGS ASAN 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC true) 0 400048 3000 None (AHC.stC true) startup_plan_segB = COk shapeC.
Proof. refine (eq_trans AsanStartupCertNCTt.certT_t _). vm_cast_no_check (@eq_refl cres (COk shapeC)). Qed.
Lemma certCT : forall r : bool,
  check ASEGS AHS.ITCn ASAN 344 LIMIT_T (XNS ASEGS ASAN 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSC r) 0 400048 3000 None (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros [|]; [exact certCT_t | exact certCT_f]. Qed.
