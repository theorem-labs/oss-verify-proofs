(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateStuck.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU.

Theorem inf_stuck : ZcU2StuckU.INF_STUCK.
Proof.
  intros St hooks s zc hd st x st' ZC N4 C U H E.
  exact (InflateStuck.inflate_hm_stuck hooks s zc hd st x st' ZC N4 C U H E).
Qed.
