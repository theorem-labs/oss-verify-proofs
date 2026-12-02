                                  
                                                                                                                                                          
                                                                                                                  
                                                                                                                                          
                         
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNCfT AsanStartupCertNCtT.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma certCT_f : check ASEGS AHS.ITCn BOTH 344 LIMIT_T (XNS ASEGS BOTH 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC false) 0 400048 3000 None (AHC.stC false) startup_plan_segB = COk shapeC.
Proof.
  refine (eq_trans (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCfT.cert_f : check ASEGS AHS.ITCn BOTH 344 LIMIT_T (XNS ASEGS BOTH 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC false) 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.StartupHSMach.HSM.BFUEL 3000 None (AHC.stC false) startup_plan_segB = COk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCfT.sh_f) _).
  vm_cast_no_check (@eq_refl cres (COk shapeC)).
Qed.
Lemma certCT_t : check ASEGS AHS.ITCn BOTH 344 LIMIT_T (XNS ASEGS BOTH 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC true) 0 400048 3000 None (AHC.stC true) startup_plan_segB = COk shapeC.
Proof.
  refine (eq_trans (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCtT.cert_t : check ASEGS AHS.ITCn BOTH 344 LIMIT_T (XNS ASEGS BOTH 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSC true) 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.StartupHSMach.HSM.BFUEL 3000 None (AHC.stC true) startup_plan_segB = COk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCtT.sh_t) _).
  vm_cast_no_check (@eq_refl cres (COk shapeC)).
Qed.
Lemma certCT : forall r : bool,
  check ASEGS AHS.ITCn BOTH 344 LIMIT_T (XNS ASEGS BOTH 344 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSC r) 0 400048 3000 None (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros [|]; [exact certCT_t | exact certCT_f]. Qed.
