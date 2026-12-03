                                  
                                                                                                                                             
                                                                                                                  
                                                                                                                     
                         
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertN2f. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2fT5.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma cert2T_f : check ASEGS AHS.IT2n BOTH 453 LIMIT_T (XNS ASEGS BOTH 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HS2 false) 0 400048 3000 None (AHC.st2 false) startup2_plan = COk shape2.
Proof.
  refine (eq_trans (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT5.n2cert_f : check ASEGS AHS.IT2n BOTH 453 LIMIT_T (XNS ASEGS BOTH 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HS2 false) 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.StartupHSMach.HSM.BFUEL 3000 None (AHC.st2 false) startup2_plan = COk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT5.n2sh_f) _).
  vm_cast_no_check (@eq_refl cres (COk shape2)).
Qed.
