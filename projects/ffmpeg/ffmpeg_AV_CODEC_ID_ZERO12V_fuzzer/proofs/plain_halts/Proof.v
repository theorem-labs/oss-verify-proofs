From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require CatalogueTop.

Theorem plain_halts_holds : Statements.plain_halts.
Proof. exact (proj1 CatalogueTop.zero12v_top). Qed.
