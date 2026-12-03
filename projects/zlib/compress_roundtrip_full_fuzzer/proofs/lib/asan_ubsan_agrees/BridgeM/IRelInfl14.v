(** * BridgeM.IRelInfl14 — the name for RT's 1.4 flavour ([Spec.PngModel.Inflate14]) in       's 1.4 bridges

                  ,            (          s1, road (A), as for             on 11-06): the BridgeM twin of
               's Bridge/IRelInfl14.v.  rt14's spec model is zlib 1.4 (route P), so BridgeM / BridgeW's LEN / LEN_ /
    CODELENS / LENLENS / TABLE / HEAD arms, their dispatch and their loop lemmas are stated against RT's 1.4 twins;
    every other arm keeps [IRelInfl.RI]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Inflate14.
Module RI14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Inflate14.
