(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2TotP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcU2LoopP.

Theorem tot_inflate_p : ZcU2LoopP.TOT_INFLATE.
Proof. exact ZcU2TotP.tot_inflate. Qed.
