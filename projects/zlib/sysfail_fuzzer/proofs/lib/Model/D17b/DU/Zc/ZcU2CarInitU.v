(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2MainU.

Theorem car_init2_u : ZcU2MainU.CAR_INIT2.
Proof.
  intros St hooks zc wb st s r st' E.
  exact (InflateCarrier.car_init2 InflateState.ivar_16 St hooks zc wb st s r st' eq_refl E).
Qed.
