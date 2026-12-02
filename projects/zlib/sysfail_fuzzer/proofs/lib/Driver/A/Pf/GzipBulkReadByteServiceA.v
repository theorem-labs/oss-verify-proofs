(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadByteNativeA GzipFetchResolvedA GzipGetcByteA.
Local Open Scope Z_scope.
Module Input:=GzipGetcSeekProviderA.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)) (fetch:forall D,GzipFetchResolvedA.depth_ok D -> GzipFetchIndexedA.specification resv D).
Lemma provider : Input.provider resv.
Proof.
  unfold Input.provider.
  first [apply fetch;vm_compute;repeat split;congruence|split;apply fetch;vm_compute;repeat split;congruence].
Qed.
Theorem read : GzipGetcByteA.service resv.
Proof. apply (GzipBulkReadByteNativeA.read resv provider);intros g [valid _];exact valid. Qed.
Definition operation:=GzipGetcByteA.operation resv read.
End Driver.
