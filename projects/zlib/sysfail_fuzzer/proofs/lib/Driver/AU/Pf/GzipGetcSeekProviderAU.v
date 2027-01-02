(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchCallAU GzipFetchIndexedAU GzipSkipLayoutNativeAU.
Local Open Scope Z_scope.
Definition depth:=DriverCloseDepthA.depth-112.
Definition child:=depth-GzipBulkFetchCallAU.frame_size.
Definition provider {rc:runConstT} (resv:list (Z*Z)):=GzipFetchIndexedAU.specification resv child /\
  GzipFetchIndexedAU.specification resv (child-144).
Lemma skip {rc:runConstT} resv (fetch:provider resv) : GzipSkipLayoutEntryAU.indexed resv child.
Proof. apply GzipSkipLayoutNativeAU.call;[vm_compute;congruence|vm_compute;congruence|reflexivity|exact (proj2 fetch)]. Qed.
Lemma refill {rc:runConstT} resv (fetch:provider resv) : GzipFetchIndexedAU.specification resv child.
Proof. exact (proj1 fetch). Qed.
