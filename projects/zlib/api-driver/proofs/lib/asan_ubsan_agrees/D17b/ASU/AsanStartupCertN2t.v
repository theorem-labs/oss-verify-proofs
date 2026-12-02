(* SPDX-License-Identifier: MIT *)
(* Start-up certificate, stage 2 (startup2_plan), on the ASan+UBSan image for CONFIG_RSEQ = true: the chk run gives
   the case split shape2t. The run is checked piece by piece in the parts AsanStartupCertN2t1 .. AsanStartupCertN2t5;
   shape2t is the shape that the last part computes. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2t5.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition shape2t : shape := Eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2t5.n2sh_t.

Lemma cert2_t : chk IT2n 453 (AHC.HS2 true) (AHC.st2 true) startup2_plan = COk shape2t.
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2t5.n2cert_t _).
  vm_cast_no_check (@eq_refl cres (COk shape2t)).
Qed.
