(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Export InffastFrame InffastFastOk InffastGfastOb InffastFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InflA_LenF_free.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 

Lemma GFOB : InflA_LenF_free.gfast_ob_stmt.
Proof. exact InffastGfastOb.gfast_ob. Qed.
Lemma FFRAME : InflA_LenF_free.fframe_stmt.
Proof. exact InffastFrame.fframe. Qed.
