(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyAcquireA InflateCopyAllocateA InflateCopyCallA InflateCopyStateA InflateCopyBodyA InflateCopyFileA InflateCopyLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
Theorem operation_23 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 23%N.
Proof.
 intro native. unfold DriverOperationsA.operation.
 eapply InflateCopyBodyA.SA_A23_proof with (G23:=InflateCopyStateA.granted) (P23:=InflateCopyStateA.pending).
 - reflexivity.
 - exact (InflateCopyAcquireA.store resv).
 - exact (InflateCopyAcquireA.want resv native).
 - exact (InflateCopyAllocateA.call resv).
 - exact (InflateCopyCallA.call resv).
 - exact (InflateCopyLogA.plain resv).
 - exact (InflateCopyLogA.pending resv).
 - exact (InflateCopyFileA.file resv native).
 - exact DriverDispatchA.exit_kit_keep.
Qed.
