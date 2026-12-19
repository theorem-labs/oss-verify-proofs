(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterBufferedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Combined.

Definition verified {rc : runConstT} (resv : list (Z * Z))
    (compress : PinnedGzipCloseAU.compress resv)
    (initialize : PinnedGzipCloseAU.initialize resv) :
    GzipWrite.Spec.contract (GzipWrite.Combined.image resv) :=
  GzipWrite.Combined.lift resv (WriterBufferedAU.write resv compress initialize).
