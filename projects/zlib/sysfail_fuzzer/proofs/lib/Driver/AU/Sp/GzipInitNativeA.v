(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceIshzSAU.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitTopZcA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitLayoutA GzipStreamInitA GzipInitializeAU.

Theorem initialize {rc : runConstT} (resv : list (Z * Z)) : GzipInitializeAU.deflate_init resv.
Proof.
  apply (GzipStreamInitA.call resv).
  apply ZdInitTopZcA2.deflateInit2_zcA_e_ok;
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GzipInitLayoutA.errno |exact GzipInitLayoutA.tables |exact GzipInitLayoutA.fake].
Qed.
