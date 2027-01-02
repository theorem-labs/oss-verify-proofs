(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrSyncAcquireAU DriverAstrSyncCursorAU DriverAstrSyncMessageAU DriverAstrSyncRunAU DriverAstrSyncStageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A22_proof SyncAcquireA SyncStageA SyncCursorA SyncRunA SyncNoteA SyncMessageA CoreCallsAU StageCallAU.
Theorem operation_22 {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 22%N.
Proof.
 intro close. unfold DriverAstrOperationsAU.operation;apply SAU_A22_proof.SAU_A22_proof.
 - reflexivity.
 - exact (DriverAstrSyncAcquireAU.acquire resv close).
 - apply DriverAstrSyncStageAU.stage,DriverAstrCallsAU.stage.
 - exact (DriverAstrSyncCursorAU.cursor resv).
 - exact (DriverAstrSyncRunAU.run resv).
 - apply SyncNoteA.note,DriverAstrCallsAU.note.
 - exact (DriverAstrSyncMessageAU.message resv).
Qed.
