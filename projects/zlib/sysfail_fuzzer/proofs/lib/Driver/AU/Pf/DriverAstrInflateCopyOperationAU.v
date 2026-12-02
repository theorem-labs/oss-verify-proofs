(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateCopyAcquireAU DriverAstrInflateCopyAllocateAU DriverAstrInflateCopyCallAU DriverAstrInflateCopyFileAU DriverAstrInflateCopyLogAU DriverAstrInflateCopyStateAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyAcquireA InflateCopyAllocateA InflateCopyCallA InflateCopyStateA InflateCopyBodyA InflateCopyFileA InflateCopyLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
Theorem operation_23 {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 23%N.
Proof.
 intro native. unfold DriverAstrOperationsAU.operation.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.SAU_A23_proof with (G23:=DriverAstrInflateCopyStateAU.granted) (P23:=DriverAstrInflateCopyStateAU.pending).
 - reflexivity.
 - exact (DriverAstrInflateCopyAcquireAU.store resv).
 - exact (DriverAstrInflateCopyAcquireAU.want resv native).
 - exact (DriverAstrInflateCopyAllocateAU.call resv).
 - exact (DriverAstrInflateCopyCallAU.call resv).
 - exact (DriverAstrInflateCopyLogAU.plain resv).
 - exact (DriverAstrInflateCopyLogAU.pending resv).
 - exact (DriverAstrInflateCopyFileAU.file resv native).
 - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep.
Qed.
