(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanStartupCertNABt1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certB_t : chk ITBn 207 (AHC.HSB true) (AHC.stB true) startup_plan_segA = COk (SHole 11).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanStartupCertNABt1.n2cert_t _).
  vm_cast_no_check (@eq_refl cres (COk (SHole 11))).
Qed.
