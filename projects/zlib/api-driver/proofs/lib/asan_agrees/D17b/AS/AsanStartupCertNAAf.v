(* SPDX-License-Identifier: MIT *)
(* Start-up certificate, stage A, on the ASan image for CONFIG_RSEQ = false: the chk run ends in the shape written in the
   statement. The run is checked piece by piece in the part AsanStartupCertNAAf1; its computed shape is the written one. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNAAf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certA_f : chk IT0n NX0 (AHC.HSA false) (asan_init false) startup_plan = COk (SHole 10).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertNAAf1.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk (SHole 10))).
Qed.
