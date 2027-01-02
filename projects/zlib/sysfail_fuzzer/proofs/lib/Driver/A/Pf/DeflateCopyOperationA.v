(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateCopyAcquireA DeflateCopyAllocateA DeflateCopyCallA DeflateCopyStateA DeflateCopyBodyA DeflateCopyFileA DeflateCopyLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
Theorem operation_12 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 12%N.
Proof.
 intro native. unfold DriverOperationsA.operation.
 eapply DeflateCopyBodyA.SA_A12_proof with (G12:=DeflateCopyStateA.granted) (P12:=DeflateCopyStateA.pending).
 - reflexivity.
 - exact (DeflateCopyAcquireA.store resv).
 - exact (DeflateCopyAcquireA.want resv native).
 - exact (DeflateCopyAllocateA.call resv).
 - exact (DeflateCopyCallA.call resv).
 - exact (DeflateCopyLogA.plain resv).
 - exact (DeflateCopyLogA.pending resv).
 - exact (DeflateCopyFileA.file resv native).
 - exact DriverDispatchA.exit_kit_keep.
Qed.
