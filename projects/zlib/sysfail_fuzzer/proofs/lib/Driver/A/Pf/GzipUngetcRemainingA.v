(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
From Stdlib Require Import List ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcServiceSiteA GzipUngetcRetrySeekA GzipUngetcPublicA
  GzipUngetcSeekActionA GzipUngetcSeekFinishA GzipGetsNativeFetchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcLookCallA GzipUngetcLookActionA GzipUngetcLookFinishA GzipUngetcLookSeekA GzipUngetcLookRetryA.
Module Service := GzipUngetcServiceSiteA.

Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining :=
  GzipFetchIndexedA.specification resv GzipUngetcSeekActionA.child.

Theorem operation : remaining -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros fetch. apply GzipUngetcPublicA.at_service_entries.
  exact (conj (GzipUngetcLookFinishA.call resv (GzipUngetcLookSeekA.reaches resv fetch (GzipUngetcLookRetryA.reaches resv fetch))) (conj (GzipUngetcRetrySeekA.call resv fetch)
    (GzipUngetcSeekFinishA.call resv fetch))).
Qed.
End Driver.
