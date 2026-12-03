(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2TotP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2LoopU.

Theorem tot_inflate_u2 : ZcU2LoopU.TOT_INFLATE.
Proof. exact ZcU2TotP.tot_inflate. Qed.
