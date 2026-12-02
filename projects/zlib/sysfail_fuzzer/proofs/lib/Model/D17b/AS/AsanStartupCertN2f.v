(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanStartupCertN2f5.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition shape2 : shape := Eval vm_compute in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanStartupCertN2f5.n2sh_f.

Lemma cert2_f : chk IT2n 453 (AHC.HS2 false) (AHC.st2 false) startup2_plan = COk shape2.
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS.AsanStartupCertN2f5.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk shape2)).
Qed.
