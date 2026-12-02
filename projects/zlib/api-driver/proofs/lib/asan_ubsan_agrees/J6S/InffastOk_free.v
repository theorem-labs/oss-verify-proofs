(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Export InffastFrame InffastFastOk InffastGfastOb InffastFfOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InflA_LenF_free.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*         efl cut: a copy of the image-free definitions of                 that the dsl side uses, so it can import them without the efl image. *)

Lemma GFOB : InflA_LenF_free.gfast_ob_stmt.
Proof. exact InffastGfastOb.gfast_ob. Qed.
Lemma FFRAME : InflA_LenF_free.fframe_stmt.
Proof. exact InffastFrame.fframe. Qed.
