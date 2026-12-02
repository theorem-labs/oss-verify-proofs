(** * DP/Zc/ZcU2SrepWrP: ZcU2MainP.SREP_WR discharged (pc-inflate           ,          ): ZiRepP.srep_inf_h_wr (isk_wr,
    laid m211) states it word for word. U's copy: DU/Zc/ZcU2SrepWrU. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcU2MainP.

Theorem srep_wr_p : ZcU2MainP.SREP_WR.
Proof. exact ZiRepP.srep_inf_h_wr. Qed.
