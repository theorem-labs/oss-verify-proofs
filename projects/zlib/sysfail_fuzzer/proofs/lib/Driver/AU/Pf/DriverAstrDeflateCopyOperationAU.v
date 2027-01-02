(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateCopyAcquireAU DriverAstrDeflateCopyAllocateAU DriverAstrDeflateCopyCallAU DriverAstrDeflateCopyFileAU DriverAstrDeflateCopyLogAU DriverAstrDeflateCopyStateAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyAcquireA DeflateCopyAllocateA DeflateCopyCallA DeflateCopyStateA DeflateCopyBodyA DeflateCopyFileA DeflateCopyLogA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
Theorem operation_12 {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 12%N.
Proof.
 intro native. unfold DriverAstrOperationsAU.operation.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateCopyBodyA.SAU_A12_proof with (G12:=DriverAstrDeflateCopyStateAU.granted) (P12:=DriverAstrDeflateCopyStateAU.pending).
 - reflexivity.
 - exact (DriverAstrDeflateCopyAcquireAU.store resv).
 - exact (DriverAstrDeflateCopyAcquireAU.want resv native).
 - exact (DriverAstrDeflateCopyAllocateAU.call resv).
 - exact (DriverAstrDeflateCopyCallAU.call resv).
 - exact (DriverAstrDeflateCopyLogAU.plain resv).
 - exact (DriverAstrDeflateCopyLogAU.pending resv).
 - exact (DriverAstrDeflateCopyFileAU.file resv native).
 - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep.
Qed.
