(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate InffastOkp to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Export InffastFrame InffastFastOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Export InffastClPinvp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Export InffastGfastOb InffastFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflA_LenFp InflA_Cl1p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Lemma GFOB : InflA_LenFp.gfast_ob_stmt.
Proof. exact InffastGfastOb.gfast_ob. Qed.
Lemma FFRAME : InflA_LenFp.fframe_stmt.
Proof. exact InffastFrame.fframe. Qed.
