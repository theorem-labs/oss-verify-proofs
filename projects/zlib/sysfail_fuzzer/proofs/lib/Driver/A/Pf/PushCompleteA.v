(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushArmA PushStageA PushReadsA PushRunA PushInvokeA PushReportA PushNotesA PushReadyReturnA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA.
Theorem read_capacity {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) : PushStageA.read_capacity resv.
Proof.
 apply PushReadsA.through, PushRunA.through, PushInvokeA.through, PushReportA.through, PushNotesA.through.
 exact (PushReadyReturnA.remaining resv native).
Qed.
Theorem operation {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) : DriverOperationsA.operation resv 10%N.
Proof. apply (PushArmA.from_staging resv native), PushStageA.from_capacity;exact (read_capacity resv native). Qed.
