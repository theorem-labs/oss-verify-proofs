(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU GzipSkipLayoutNativeAU.
 
From Stdlib Require Import List ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrScopedOperationAU DriverAstrUngetcPublicAU
  DriverAstrUngetcServiceSiteAU GzipUngetcRetrySeekAU GzipUngetcSeekActionAU GzipGetsNativeFetchAU GzipSkipNativeAU GzipUngetcSeekFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookCallAU GzipUngetcLookActionAU GzipUngetcLookFinishAU GzipUngetcLookSeekAU GzipUngetcLookRetryAU.
Module Service := DriverAstrUngetcServiceSiteAU.

Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining :=
  GzipFetchIndexedAU.specification resv (GzipUngetcSeekActionAU.child-144)%Z.

Theorem operation : remaining -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros refill. apply DriverAstrUngetcPublicAU.at_service_entries.
  pose proof (GzipSkipLayoutNativeAU.call resv GzipUngetcSeekActionAU.child eq_refl ltac:(vm_compute;discriminate) eq_refl refill) as seek.
  exact (conj (GzipUngetcLookFinishAU.call resv (GzipUngetcLookSeekAU.reaches resv seek (GzipUngetcLookRetryAU.reaches resv seek)))
    (conj (GzipUngetcRetrySeekAU.call resv seek) (GzipUngetcSeekFinishAU.call resv seek))).
Qed.
End Driver.
