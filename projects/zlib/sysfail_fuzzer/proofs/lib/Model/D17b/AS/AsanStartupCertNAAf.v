(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanStartupCertNAAf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certA_f : chk IT0n NX0 (AHC.HSA false) (asan_init false) startup_plan = COk (SHole 10).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanStartupCertNAAf1.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk (SHole 10))).
Qed.
