(* SPDX-License-Identifier: MIT *)
(** * AsanUbsanHaltsRow: [Statements.asan_ubsan_halts] with no open premise.

    [AsanTopsL.asan_ubsan_halts_top_l] (the statement's budget reached from [target_alloc_limit] by the limit-lowering
    lemma) at the HALTS fact [AsanUbsanHaltsSrzHi.asan_ubsan_halts_hi_closed], moved from the ASan+UBSan world image to
    the release image [Images.asan_ubsan] by the agreement library's own image equation
    [Top.Thm_asan_ubsan_agrees.world_asan_ubsan_is_images] (from [Join/ImageJoin.image_join_asan_ubsan]). *)
From OSSVerify.zlib.api_driver Require Statements Images.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Top.Thm_asan_ubsan_agrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.ApiHalts Require AsanTopsL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.HaltsBridge Require AsanUbsanHaltsSrzHi.

Theorem asan_ubsan_halts_row : Statements.asan_ubsan_halts.
Proof.
  apply AsanTopsL.asan_ubsan_halts_top_l.
  rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Top.Thm_asan_ubsan_agrees.world_asan_ubsan_is_images.
  exact AsanUbsanHaltsSrzHi.asan_ubsan_halts_hi_closed.
Qed.
