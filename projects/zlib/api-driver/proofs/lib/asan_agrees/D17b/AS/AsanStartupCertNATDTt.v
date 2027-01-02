(* SPDX-License-Identifier: MIT *)
(* One certificate of the target-limit twin of AsanStartupCertNA: stage D, CONFIG_RSEQ = true, the check at LIMIT_T =
   target_alloc_limit over ASEGS with XNS ASEGS ASAN nx LIMIT_T and AsanStartup.XE0 / XB0, in the form AsanBootT.seg_soundT
   consumes. The run is checked piece by piece in AsanStartupCertNATDt1; here it is joined to shapeD (AsanStartupCertNA). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlanAsan AsanHoleStates AsanHSChains AsanStartupCertNA AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNATDt1.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma certDT_t : check ASEGS AHS.ITDn ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD true) 0 400048 3000 None (AHC.stD true) startup_plan_segC = COk shapeD.
Proof. refine (eq_trans AsanStartupCertNATDt1.n2certT_t _). vm_cast_no_check (@eq_refl cres (COk shapeD)). Qed.
