(* SPDX-License-Identifier: MIT *)
(* The target-limit twin of AsanStartupCertN2t (stage 2, CONFIG_RSEQ = true) on the launch block: the same check over the
   same computed hole states (AsanHSChains) at LIMIT_T = target_alloc_limit, in the form AsanBootT.seg_soundT consumes. The
   shape is AsanStartupCertN2t.shape2t. The run is checked piece by piece in AsanStartupCertN2tT1 .. AsanStartupCertN2tT5;
   here the certificate is that run joined to shape2t. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlan2Asan AsanHoleStates AsanHSChains AsanStartupCertN2t AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertN2tT5.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma cert2T_t : check ASEGS AHS.IT2n ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HS2 true) 0 400048 3000 None (AHC.st2 true) startup2_plan = COk shape2t.
Proof. refine (eq_trans AsanStartupCertN2tT5.n2certT_t _). vm_cast_no_check (@eq_refl cres (COk shape2t)). Qed.
