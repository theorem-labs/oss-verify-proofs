(* SPDX-License-Identifier: MIT *)
(** * AsanHaltsRow: [Statements.asan_halts] with no open premise.

    [AsanTopsL.asan_halts_top_l] (the statement's budget reached from [target_alloc_limit] by the limit-lowering
    lemma) at the HALTS fact [AsanHaltsSrzHi.asan_halts_hi_closed], moved to the release image [Images.asan] by the
    agreement library's image equality [Top.Thm_asan_agrees.world_asan_is_images]. *)
From OSSVerify.zlib.api_driver Require Statements Images.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Top.Thm_asan_agrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_halts.ApiHalts Require AsanTopsL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_halts.HaltsBridge Require AsanHaltsSrzHi.

Theorem asan_halts_row : Statements.asan_halts.
Proof.
  apply AsanTopsL.asan_halts_top_l.
  rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Top.Thm_asan_agrees.world_asan_is_images.
  exact AsanHaltsSrzHi.asan_halts_hi_closed.
Qed.
