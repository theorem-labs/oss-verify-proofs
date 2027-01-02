(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdInitTopZcA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitLayoutA GzipStreamInitA GzipInitializeA.

Theorem initialize {rc : runConstT} (resv : list (Z * Z)) : GzipInitializeA.deflate_init resv.
Proof.
  apply (GzipStreamInitA.call resv).
  apply ZdInitTopZcA2.deflateInit2_zcA_e_ok;
    first [exact GzipInitLayoutA.errno |exact GzipInitLayoutA.tables |exact GzipInitLayoutA.fake].
Qed.
