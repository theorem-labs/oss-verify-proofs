(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushArmA PushStageA InflatePushStagedA GzipWriterCompressionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitializeA GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA.

Definition remaining (opcodes:list N) := remove N.eq_dec 20%N (remove N.eq_dec 10%N opcodes).

Section Staged.
Context {rc:runConstT} (resv:list (Z*Z)).
Let close := CloseAsan.close resv (GzipWriterCompressionA.remaining resv)
  (GzipInitializeA.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzipInitNativeA.initialize resv)).

Theorem rows opcodes (deflate:PushStageA.read_capacity resv) (inflate:InflatePushStagedA.remaining resv)
    (other:forall k,In k (remaining opcodes) -> DriverStackOperationA.at_dispatch resv k) :
  forall k,In k opcodes -> DriverStackOperationA.at_dispatch resv k.
Proof.
  intros k member. destruct (N.eq_dec k 10) as [->|not_deflate].
  - apply DriverStackOperationA.at_dispatch_of.
    exact (PushArmA.from_staging resv close (PushStageA.from_capacity resv deflate)).
  - destruct (N.eq_dec k 20) as [->|not_inflate].
    + apply DriverStackOperationA.at_dispatch_of. exact (InflatePushStagedA.staged resv close inflate).
    + apply other,in_in_remove; [exact not_inflate|]. apply in_in_remove;assumption.
Qed.
End Staged.
