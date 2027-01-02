(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan StartupPlanAsan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanStartupCertNCf AsanStartupCertNCt.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Definition shapeC : shape := Eval vm_compute in AsanStartupCertNCf.sh_f.

Lemma certC_f : chk ITCn 344 (AHC.HSC false) (AHC.stC false) startup_plan_segB = COk shapeC.
Proof. refine (eq_trans AsanStartupCertNCf.cert_f _). vm_cast_no_check (@eq_refl cres (COk shapeC)). Qed.
Lemma certC_t : chk ITCn 344 (AHC.HSC true) (AHC.stC true) startup_plan_segB = COk shapeC.
Proof. refine (eq_trans AsanStartupCertNCt.cert_t _). vm_cast_no_check (@eq_refl cres (COk shapeC)). Qed.
Lemma certC : forall r, chk ITCn 344 (AHC.HSC r) (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros [|]; [exact certC_t | exact certC_f]. Qed.
