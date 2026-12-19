(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderExtraFlagA DefHeaderScalarRunA GzipWriterCompressionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA GzipInitializeA GzipInitNativeA.

Theorem at_dispatch {rc:runConstT} (resv:list (Z*Z))
    (remaining:DefHeaderExtraFlagA.selected resv) :
  DriverStackOperationA.at_dispatch resv 8%N.
Proof.
  apply DriverStackOperationA.at_dispatch_of.
  apply (DefHeaderScalarRunA.from_extra resv
    (CloseAsan.close resv (GzipWriterCompressionA.remaining resv)
      (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv)))).
  exact (DefHeaderExtraFlagA.enter resv remaining).
Qed.
