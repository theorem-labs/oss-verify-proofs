(** * DU/Zc/ZcU2StuckOk: ZcU2StuckU.INF_STUCK discharged (pc-inflate           , C4 of the   's        close-out):
    spec/zmodel/InflateStuck.inflate_hm_stuck states INF_STUCK's body word for word (InflateInvCall.zcall_ok for
    u2_zcall_ok, its verbatim body). U and P both take this one statement (ZcU2LoopU / LoopP, ZcU2MainU / MainP). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateStuck.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU.

Theorem inf_stuck : ZcU2StuckU.INF_STUCK.
Proof.
  intros St hooks s zc hd st x st' ZC N4 C U H E.
  exact (InflateStuck.inflate_hm_stuck hooks s zc hd st x st' ZC N4 C U H E).
Qed.
