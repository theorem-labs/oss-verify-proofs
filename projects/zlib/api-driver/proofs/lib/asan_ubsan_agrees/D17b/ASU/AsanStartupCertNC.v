(* SPDX-License-Identifier: MIT *)
(* Start-up certificate, stage C, on the launch block of the ASan+UBSan image, for both CONFIG_RSEQ values. The shape
   (the S2 split by the near-top cases of AT_RANDOM's shadow word) is the computed one (only hole leaves). Each run is
   checked piece by piece in the kernel by AsanStartupCertNCf / AsanStartupCertNC_t over the stage-C path states;
   shapeC is the normal form of the shape they compute. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertNCf AsanStartupCertNC_t.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition shapeC : shape := Eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCf.sh_f.

Lemma certC_f : chk ITCn 344 (AHC.HSC false) (AHC.stC false) startup_plan_segB = COk shapeC.
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNCf.cert_f _).
  vm_cast_no_check (@eq_refl cres (COk shapeC)).
Qed.
Lemma certC_t : chk ITCn 344 (AHC.HSC true) (AHC.stC true) startup_plan_segB = COk shapeC.
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertNC_t.cert_t _).
  vm_cast_no_check (@eq_refl cres (COk shapeC)).
Qed.
Lemma certC : forall r, chk ITCn 344 (AHC.HSC r) (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros [|]; [exact certC_t | exact certC_f]. Qed.
