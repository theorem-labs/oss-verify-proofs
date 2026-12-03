(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkFetchCallA GzipFetchIndexedA.
Local Open Scope Z_scope.
Definition depth:=DriverCloseDepthA.depth-112.
Definition child:=depth-GzipBulkFetchCallA.frame_size.
Definition provider {rc:runConstT} (resv:list (Z*Z)):=GzipFetchIndexedA.specification resv child.
Lemma skip {rc:runConstT} resv (fetch:provider resv) : GzipFetchIndexedA.specification resv child.
Proof. exact fetch. Qed.
Lemma refill {rc:runConstT} resv (fetch:provider resv) : GzipFetchIndexedA.specification resv child.
Proof. exact fetch. Qed.
