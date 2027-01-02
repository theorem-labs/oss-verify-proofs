(** * DP/Zc/ZcU2TotLoopP: ZcU2LoopP.TOT_INFLATE discharged (pc-inflate           ): the same text as ZcU2LoopU's, so unit-d's
    DU/Zc/ZcU2TotP.tot_inflate closes it. U's copy: DU/Zc/ZcU2TotU. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2TotP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcU2LoopP.

Theorem tot_inflate_p : ZcU2LoopP.TOT_INFLATE.
Proof. exact ZcU2TotP.tot_inflate. Qed.
