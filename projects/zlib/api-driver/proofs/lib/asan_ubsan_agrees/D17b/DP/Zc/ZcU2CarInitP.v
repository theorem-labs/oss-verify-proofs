(** * DP/Zc/ZcU2CarInitP: ZcU2MainP.CAR_INIT2 discharged (pc-inflate           ,                    ): inflateInit2_'s fresh
    state at ivar_16 keeps the carrier, InflateCarrier.car_init2 (iv_aux ivar_16 = true). U's copy: DU/Zc/ZcU2CarInitU. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcU2MainP.

Theorem car_init2_p : ZcU2MainP.CAR_INIT2.
Proof.
  intros St hooks zc wb st s r st' E.
  exact (InflateCarrier.car_init2 InflateState.ivar_16 St hooks zc wb st s r st' eq_refl E).
Qed.
