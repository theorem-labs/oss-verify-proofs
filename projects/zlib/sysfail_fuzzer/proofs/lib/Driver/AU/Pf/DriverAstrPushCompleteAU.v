(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushArmAU DriverAstrPushStageAU DriverAstrPushReadsAU DriverAstrPushRunAU DriverAstrPushInvokeAU DriverAstrPushReportAU DriverAstrPushNotesAU DriverAstrPushReadyReturnAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA.
Theorem read_capacity {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) : DriverAstrPushStageAU.read_capacity resv.
Proof.
 apply DriverAstrPushReadsAU.through, DriverAstrPushRunAU.through, DriverAstrPushInvokeAU.through, DriverAstrPushReportAU.through, DriverAstrPushNotesAU.through.
 exact (DriverAstrPushReadyReturnAU.remaining resv native).
Qed.
Theorem operation {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 10%N.
Proof. apply (DriverAstrPushArmAU.from_staging resv native), DriverAstrPushStageAU.from_capacity;exact (read_capacity resv native). Qed.
