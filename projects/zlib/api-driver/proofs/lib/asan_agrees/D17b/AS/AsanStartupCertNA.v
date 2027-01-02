(* SPDX-License-Identifier: MIT *)
(*            (               )             start-up certificate, stage A, on the launch block of lps         , for
   both CONFIG_RSEQ values, over the computed hole states (AsanHSChains). Plain vm_compute certificates (no replay):
   the check runs once, at Qed. Also the stage B and D certificates (short). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.
(*                   ,                             each check now runs in its own file (AsanStartupCertNAAf, AsanStartupCertNAAt, AsanStartupCertNABf, AsanStartupCertNABt, AsanStartupCertNADf, AsanStartupCertNADt); this file keeps every name and statement and takes each certificate from its part. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNAAf AsanStartupCertNAAt AsanStartupCertNABf AsanStartupCertNABt AsanStartupCertNADf AsanStartupCertNADt.

Definition shapeA : shape := SHole 10.
Definition shapeB : shape := SHole 11.
Definition shapeD : shape := SCase (EVar 5) 524277 (SHole 0) (SHole 0).

Lemma certA_f : chk IT0n NX0 (AHC.HSA false) (asan_init false) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNAAf.certA_f. Qed.
Lemma certA_t : chk IT0n NX0 (AHC.HSA true) (asan_init true) startup_plan = COk shapeA.
Proof. exact AsanStartupCertNAAt.certA_t. Qed.
Lemma certA : forall r, chk IT0n NX0 (AHC.HSA r) (asan_init r) startup_plan = COk shapeA.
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
