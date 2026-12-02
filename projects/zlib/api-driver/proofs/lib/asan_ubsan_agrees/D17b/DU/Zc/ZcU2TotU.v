(** * DU/Zc/ZcU2TotU: ZcU2LoopU.TOT_INFLATE discharged (pc-inflate           ,          ): unit-d's ZcU2TotP.tot_inflate
    (spec/zmodel/InflateTot.inflate_hm_tot) states TOT_INFLATE's body word for word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2TotP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LoopU.

Theorem tot_inflate_u2 : ZcU2LoopU.TOT_INFLATE.
Proof. exact ZcU2TotP.tot_inflate. Qed.
