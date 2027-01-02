(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A22_proof SyncAcquireA SyncStageA SyncCursorA SyncRunA SyncNoteA SyncMessageA CoreCallsA StageCallA.
Definition operation_with_trace {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  SA_A22_proof.operation resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA
    AInstanceFSA.AI_SA DriverRuntimeKitA.kit op.

Theorem operation_22 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> operation_with_trace resv 22%N.
Proof.
 intro close. unfold operation_with_trace;apply SA_A22_proof.SA_A22_proof.
 - reflexivity.
 - exact (SyncAcquireA.acquire resv close).
 - apply SyncStageA.stage,StageCallA.stage_call.
 - exact (SyncCursorA.cursor resv).
 - exact (SyncRunA.run resv).
 - apply SyncNoteA.note,CoreCallsA.note_call.
 - exact (SyncMessageA.message resv).
Qed.
