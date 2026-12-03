                                  
                                                                                                                                                                                                                                                                                     
                                                                                                                     
                                                                                                                       
                                                                                                                   
                                                                                                            
                                                                                                    
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
                                                                                                                                                                                                                                                                                                                        
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATATf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATATt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATBTf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATBTt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATDTf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNATDTt.
Lemma certAT_f : check ASEGS AHS.IT0n BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA false) 0 400048 3000 None (both_init false) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNATATf.certAT_f. Qed.
Lemma certAT_t : check ASEGS AHS.IT0n BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA true) 0 400048 3000 None (both_init true) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNATATt.certAT_t. Qed.
Lemma certAT : forall r : bool,
  check ASEGS AHS.IT0n BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSA r) 0 400048 3000 None (both_init r) startup_plan = COk shapeA.
Proof. intros [|]; [exact certAT_t | exact certAT_f]. Qed.

Lemma certBT_f : check ASEGS AHS.ITBn BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB false) 0 400048 3000 None (AHC.stB false) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNATBTf.certBT_f. Qed.
Lemma certBT_t : check ASEGS AHS.ITBn BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB true) 0 400048 3000 None (AHC.stB true) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNATBTt.certBT_t. Qed.
Lemma certBT : forall r : bool,
  check ASEGS AHS.ITBn BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSB r) 0 400048 3000 None (AHC.stB r) startup_plan_segA = COk shapeB.
Proof. intros [|]; [exact certBT_t | exact certBT_f]. Qed.

Lemma certDT_f : check ASEGS AHS.ITDn BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD false) 0 400048 3000 None (AHC.stD false) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNATDTf.certDT_f. Qed.
Lemma certDT_t : check ASEGS AHS.ITDn BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD true) 0 400048 3000 None (AHC.stD true) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNATDTt.certDT_t. Qed.
Lemma certDT : forall r : bool,
  check ASEGS AHS.ITDn BOTH 394 LIMIT_T (XNS ASEGS BOTH 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSD r) 0 400048 3000 None (AHC.stD r) startup_plan_segC = COk shapeD.
Proof. intros [|]; [exact certDT_t | exact certDT_f]. Qed.
