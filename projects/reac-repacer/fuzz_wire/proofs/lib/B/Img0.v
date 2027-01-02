(* Modified by Theorem Labs: copied from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/B/Img0.v at recipes (a recipes commit newer than the unit's base) for reac-repacer/fuzz_uci; the image module moved to fuzz_uci's ASan+UBSan image (OSSVerify.reac_repacer.fuzz_uci.images.AsanUbsan); module path OSSVerify.Proofs.reac_repacer.fuzz_uci.lib. *)
(* Theorem Labs, 2026-11: the line above describes reac-repacer/fuzz_uci's lib/B/Img0.v; this file is that file for reac-repacer/fuzz_wire, with its module paths changed from fuzz_uci to fuzz_wire: the image module is fuzz_wire's ASan+UBSan image. *)
Require OSSVerify.reac_repacer.fuzz_wire.images.AsanUbsan.

Definition rsegs := OSSVerify.reac_repacer.fuzz_wire.images.AsanUbsan.M.loaded_segments.
