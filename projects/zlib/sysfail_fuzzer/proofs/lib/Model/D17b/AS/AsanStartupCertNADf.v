(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanStartupCertNADf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certD_f : chk ITDn 394 (AHC.HSD false) (AHC.stD false) startup_plan_segC = COk (SCase (EVar 5) 524277 (SHole 0) (SHole 0)).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanStartupCertNADf1.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk (SCase (EVar 5) 524277 (SHole 0) (SHole 0)))).
Qed.
