(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcU2MainP.

Theorem srep_wr_p : ZcU2MainP.SREP_WR.
Proof. exact ZiRepP.srep_inf_h_wr. Qed.
