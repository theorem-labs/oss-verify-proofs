(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2MainU.

Theorem srep_wr_u : ZcU2MainU.SREP_WR.
Proof. exact ZiRepU.srep_inf_h_wr. Qed.
