(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadByteNativeAU GzipFetchResolvedAU GzipGetcByteAU.
Local Open Scope Z_scope.
Module Input:=GzipGetcSeekProviderAU.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)) (fetch:forall D,GzipFetchResolvedAU.depth_ok D -> GzipFetchIndexedAU.specification resv D).
Lemma provider : Input.provider resv.
Proof.
  unfold Input.provider.
  first [apply fetch;vm_compute;repeat split;congruence|split;apply fetch;vm_compute;repeat split;congruence].
Qed.
Theorem read : GzipGetcByteAU.service resv.
Proof. apply (GzipBulkReadByteNativeAU.read resv provider);intros g [valid _];exact valid. Qed.
Definition operation:=GzipGetcByteAU.operation resv read.
End Driver.
