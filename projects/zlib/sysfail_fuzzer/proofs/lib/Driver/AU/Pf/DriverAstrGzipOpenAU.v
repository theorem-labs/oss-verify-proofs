(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenOperationAU DriverAstrOperationsAU
  DriverAstrFinishAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require StringOperationA.

Section Open.
Context {rc:runConstT} (resv:list (Z*Z)).

Definition supplied := GzipOpenOperationAU.supplied_for resv DriverAstrRepAU.rep.

Theorem operation : supplied -> DriverAstrOperationsAU.at_dispatch resv 35%N.
Proof.
  exact (GzipOpenOperationAU.run_for resv DriverAstrRepAU.rep
    (StringOperationA.framed resv DriverAstrRepAU.rep DriverAstrRepAU.frame DriverAstrRepAU.vm DriverAstrStreamLawsAU.arena)
    (@DriverAstrFinishAU.post rc)).
Qed.
End Open.
