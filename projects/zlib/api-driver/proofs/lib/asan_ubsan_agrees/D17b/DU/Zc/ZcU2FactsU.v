(** * DU/Zc/ZcU2FactsU: uncompress2's three named model facts (ZcU2StepU), discharged at ivar_16 (pc-inflate           ,
    routed by                    ). Machine-free; U and P (ZcU2MainU / ZcU2MainP take the same ZcU2StepU names).
    - [car_inflate_u2 : CAR_INFLATE]: InflateCarInflate.car_inflate.
    - [ui_inflate_u2 : UI_INFLATE]: InflateUiInflate.ui_inflate (InflateCall.inflate_p_post through the hm bridge).
    - [ui_init2_u2 : UI_INIT2]: InflateUiInflate.ui_init2 (car_init2 + InflateInvApi.reset_ok).
    ZcU2StuckU.u2_zcall_ok is InflateInvCall.zcall_ok's text, restated lia-neutral, so the two convert. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateInvCall InflateCarInflate
  InflateUiInflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU.

Lemma u2_zcall_ok_zcall : forall zc, ZcU2StuckU.u2_zcall_ok zc -> InflateInvCall.zcall_ok zc.
Proof. intros zc H. exact H. Qed.

Theorem car_inflate_u2 : ZcU2StepU.CAR_INFLATE.
Proof.
  intros St hooks s zc flush hd st x st' ZC N4 E C.
  exact (InflateCarInflate.car_inflate InflateState.ivar_16 hooks s zc flush hd st x st' eq_refl (u2_zcall_ok_zcall zc ZC) N4 E C).
Qed.

Theorem ui_inflate_u2 : ZcU2StepU.UI_INFLATE.
Proof.
  intros St hooks s zc flush hd st x st' ZC N4 E C U.
  exact (InflateUiInflate.ui_inflate InflateState.ivar_16 hooks s zc flush hd st x st' (u2_zcall_ok_zcall zc ZC) N4 E C U).
Qed.

Theorem ui_init2_u2 : ZcU2StepU.UI_INIT2.
Proof.
  intros St hooks zc wb st s r st' E.
  exact (InflateUiInflate.ui_init2 InflateState.ivar_16 hooks zc wb st s r st' eq_refl E).
Qed.
