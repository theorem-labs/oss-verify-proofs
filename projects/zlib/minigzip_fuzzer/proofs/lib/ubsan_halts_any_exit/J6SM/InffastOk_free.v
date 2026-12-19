(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Export InffastFrame InffastFastOk InffastGfastOb InffastFfOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6SM Require InflA_LenF_free.   (* r2c (pc-inflate 11-04): J6SM's, without the example_flush image *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*         efl cut: a copy of the image-free definitions of J6S/InffastOk.v that the dsl side uses, so it can import them without the efl image. *)

Lemma GFOB : InflA_LenF_free.gfast_ob_stmt.
Proof. exact InffastGfastOb.gfast_ob. Qed.
Lemma FFRAME : InflA_LenF_free.fframe_stmt.
Proof. exact InffastFrame.fframe. Qed.
