(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateInvCall InflateCarInflate InflateUiInflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2StepUS.

Lemma u2_zcall_ok_zcall : forall zc, ZcU2StuckU.u2_zcall_ok zc -> InflateInvCall.zcall_ok zc.
Proof. intros zc H. exact H. Qed.

Theorem car_inflate_u2 : ZcU2StepUS.CAR_INFLATE.
Proof.
  intros St hooks s zc flush hd st x st' ZC N4 E C.
  exact (InflateCarInflate.car_inflate InflateState.ivar_16 hooks s zc flush hd st x st' eq_refl (u2_zcall_ok_zcall zc ZC) N4 E C).
Qed.

Theorem ui_inflate_u2 : ZcU2StepUS.UI_INFLATE.
Proof.
  intros St hooks s zc flush hd st x st' ZC N4 E C U.
  exact (InflateUiInflate.ui_inflate InflateState.ivar_16 hooks s zc flush hd st x st' (u2_zcall_ok_zcall zc ZC) N4 E C U).
Qed.

Theorem ui_init2_u2 : ZcU2StepUS.UI_INIT2.
Proof.
  intros St hooks zc wb st s r st' E.
  exact (InflateUiInflate.ui_init2 InflateState.ivar_16 hooks zc wb st s r st' eq_refl E).
Qed.
