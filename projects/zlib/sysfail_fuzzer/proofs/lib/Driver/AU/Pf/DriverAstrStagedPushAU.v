(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushArmAU DriverAstrPushStageAU DriverAstrInflatePushStagedAU GzipWriterCompressionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU.

Definition remaining (opcodes:list N) := remove N.eq_dec 20%N (remove N.eq_dec 10%N opcodes).

Section Staged.
Context {rc:runConstT} (resv:list (Z*Z)).
Let close := CloseCombined.close resv (GzipWriterCompressionAU.remaining resv)
  (GzipInitializeAU.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv)).

Theorem rows opcodes (deflate:DriverAstrPushStageAU.read_capacity resv) (inflate:DriverAstrInflatePushStagedAU.remaining resv)
    (other:forall k,In k (remaining opcodes) -> DriverAstrOperationsAU.at_dispatch resv k) :
  forall k,In k opcodes -> DriverAstrOperationsAU.at_dispatch resv k.
Proof.
  intros k member. destruct (N.eq_dec k 10) as [->|not_deflate].
  - apply DriverAstrOperationsAU.at_dispatch_of.
    exact (DriverAstrPushArmAU.from_staging resv close (DriverAstrPushStageAU.from_capacity resv deflate)).
  - destruct (N.eq_dec k 20) as [->|not_inflate].
    + apply DriverAstrOperationsAU.at_dispatch_of. exact (DriverAstrInflatePushStagedAU.staged resv close inflate).
    + apply other,in_in_remove; [exact not_inflate|]. apply in_in_remove;assumption.
Qed.
End Staged.
