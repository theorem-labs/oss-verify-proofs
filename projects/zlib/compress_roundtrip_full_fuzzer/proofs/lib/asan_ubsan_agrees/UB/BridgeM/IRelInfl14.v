(* U twin of                      (                       ,                         's rewrite,                   ): NEW at zlib 1.4 (              's RT14 road); Requires and qualified paths of the U-sensitive modules point at their UB twins; 0 blocks merged with the UB edits of the 1.3.1 sibling                      ; Section RtBudS around the body. *)
(** * BridgeM.IRelInfl14 — the name for RT's 1.4 flavour ([Spec.PngModel.Inflate14]) in       's 1.4 bridges

                  ,            (          s1, road (A), as for             on 11-06): the BridgeM twin of
               's Bridge/IRelInfl14.v.  rt14's spec model is zlib 1.4 (route P), so BridgeM / BridgeW's LEN / LEN_ /
    CODELENS / LENLENS / TABLE / HEAD arms, their dispatch and their loop lemmas are stated against RT's 1.4 twins;
    every other arm keeps [IRelInfl.RI]. *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Module RI14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.


Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
