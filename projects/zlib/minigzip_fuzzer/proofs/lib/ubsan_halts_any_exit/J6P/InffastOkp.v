(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InffastOk carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Export InffastFrame InffastFastOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Export InffastClPinvp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Export InffastGfastOb InffastFfOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflA_LenFp InflA_Cl1p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* P2-A: ffok_stmt / fastok_stmt are J6U's pinvc forms now (E9p); like J6U's ICall6 (FFOKc / FASTOKc), the P
   call layer takes them as named hypotheses, so the J6S pinv discharges are gone. *)
Lemma GFOB : InflA_LenFp.gfast_ob_stmt.
Proof. exact InffastGfastOb.gfast_ob. Qed.
Lemma FFRAME : InflA_LenFp.fframe_stmt.
Proof. exact InffastFrame.fframe. Qed.
(* P2-A: Cl1p's cl_pinv_stmt is over pinvc now;        's InffastClPinvP (J6U's InffastClPinvU on P) is its
   discharge, else ICall6p's CLPINVc as J6U's ICall6. The J6S pinv proof is dropped. *)
