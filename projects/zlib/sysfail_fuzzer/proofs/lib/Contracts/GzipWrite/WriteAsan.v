(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterBufferedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Asan.

Definition verified {rc : runConstT} (resv : list (Z * Z))
    (compress : PinnedGzipCloseA.compress resv)
    (initialize : PinnedGzipCloseA.initialize resv) :
    GzipWrite.Spec.contract (GzipWrite.Asan.image resv) :=
  GzipWrite.Asan.lift resv (WriterBufferedA.write resv compress initialize).
