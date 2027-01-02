                                  
                                                                                                                                                                                                                                                                                    
                                                                                                                   
                                                                                                                    
                                                                               
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.
                                                                                                                                                                                                                                                                                                            
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNAAf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNAAt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNABf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNABt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNADf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNADt.

Definition shapeA : shape := SHole 10.
Definition shapeB : shape := SHole 11.
Definition shapeD : shape := SCase (EVar 5) 524277 (SHole 0) (SHole 0).

Lemma certA_f : chk IT0n NX0 (AHC.HSA false) (both_init false) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNAAf.certA_f. Qed.
Lemma certA_t : chk IT0n NX0 (AHC.HSA true) (both_init true) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNAAt.certA_t. Qed.
Lemma certA : forall r, chk IT0n NX0 (AHC.HSA r) (both_init r) startup_plan = COk shapeA.
Proof. intros [|]; [exact certA_t | exact certA_f]. Qed.

Lemma certB_f : chk ITBn 207 (AHC.HSB false) (AHC.stB false) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNABf.certB_f. Qed.
Lemma certB_t : chk ITBn 207 (AHC.HSB true) (AHC.stB true) startup_plan_segA = COk shapeB.
Proof. exact AsanStartupCertNABt.certB_t. Qed.
Lemma certB : forall r, chk ITBn 207 (AHC.HSB r) (AHC.stB r) startup_plan_segA = COk shapeB.
Proof. intros [|]; [exact certB_t | exact certB_f]. Qed.

Lemma certD_f : chk ITDn 394 (AHC.HSD false) (AHC.stD false) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNADf.certD_f. Qed.
Lemma certD_t : chk ITDn 394 (AHC.HSD true) (AHC.stD true) startup_plan_segC = COk shapeD.
Proof. exact AsanStartupCertNADt.certD_t. Qed.
Lemma certD : forall r, chk ITDn 394 (AHC.HSD r) (AHC.stD r) startup_plan_segC = COk shapeD.
Proof. intros [|]; [exact certD_t | exact certD_f]. Qed.
