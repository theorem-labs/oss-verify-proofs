(* SPDX-License-Identifier: MIT *)
(* Start-up certificate, stage D, on the ASan image for CONFIG_RSEQ = false: the chk run ends in the shape written in the
   statement. The run is checked piece by piece in the part AsanStartupCertNADf1; its computed shape is the written one. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartupCertNADf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certD_f : chk ITDn 394 (AHC.HSD false) (AHC.stD false) startup_plan_segC = COk (SCase (EVar 5) 524277 (SHole 0) (SHole 0)).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS.AsanStartupCertNADf1.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk (SCase (EVar 5) 524277 (SHole 0) (SHole 0)))).
Qed.
