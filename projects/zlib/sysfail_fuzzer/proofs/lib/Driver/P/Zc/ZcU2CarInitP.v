(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcU2MainP.

Theorem car_init2_p : ZcU2MainP.CAR_INIT2.
Proof.
  intros St hooks zc wb st s r st' E.
  exact (InflateCarrier.car_init2 InflateState.ivar_16 St hooks zc wb st s r st' eq_refl E).
Qed.
