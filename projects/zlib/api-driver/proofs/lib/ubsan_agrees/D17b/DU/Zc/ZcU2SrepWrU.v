(** * DU/Zc/ZcU2SrepWrU: ZcU2MainU.SREP_WR discharged (pc-inflate           ,          ): ZiRepU.srep_inf_h_wr (isk_wr,
    laid m211) states it word for word. P's copy: DP/Zc/ZcU2SrepWrP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2MainU.

Theorem srep_wr_u : ZcU2MainU.SREP_WR.
Proof. exact ZiRepU.srep_inf_h_wr. Qed.
