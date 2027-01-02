(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderExtraFlagAU DriverAstrDefHeaderScalarRunAU GzipWriterCompressionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.

Theorem at_dispatch {rc:runConstT} (resv:list (Z*Z))
    (remaining:DriverAstrDefHeaderExtraFlagAU.selected resv) :
  DriverAstrOperationsAU.at_dispatch resv 8%N.
Proof.
  apply DriverAstrOperationsAU.at_dispatch_of.
  apply (DriverAstrDefHeaderScalarRunAU.from_extra resv
    (CloseCombined.close resv (GzipWriterCompressionAU.remaining resv)
      (GzipInitializeAU.initialize resv (GzipInitNativeA.initialize resv)))).
  exact (DriverAstrDefHeaderExtraFlagAU.enter resv remaining).
Qed.
