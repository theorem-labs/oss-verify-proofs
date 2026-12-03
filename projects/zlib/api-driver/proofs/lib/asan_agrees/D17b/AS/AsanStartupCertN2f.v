(* SPDX-License-Identifier: MIT *)
(* Start-up certificate, stage 2 (startup2_plan), on the ASan image for CONFIG_RSEQ = false: the chk run gives the
   case split shape2. The run is checked piece by piece in the parts AsanStartupCertN2f1 .. AsanStartupCertN2f5;
   shape2 is the shape that the last part computes. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertN2f5.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition shape2 : shape := Eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2f5.n2sh_f.

Lemma cert2_f : chk IT2n 453 (AHC.HS2 false) (AHC.st2 false) startup2_plan = COk shape2.
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertN2f5.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk shape2)).
Qed.
