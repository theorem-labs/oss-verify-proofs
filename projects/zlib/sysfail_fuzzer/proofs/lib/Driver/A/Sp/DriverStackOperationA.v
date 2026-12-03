(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA LocPin0InstSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverSyncUnwindA DriverSlotsA DriverCallerFrameA.

Definition at_dispatch {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  ArmStmtSA.arm_stmtSAx_for resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA
    AInstanceFSA.AI_SA
    (fun F FB sv m => DriverRuntimeKitA.kit m /\ DriverSyncUnwindA.ready AInstanceFSA.AI_SA F FB sv m
      /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_arm F sv m) op.

Lemma at_dispatch_of {rc : runConstT} resv op :
  DriverOperationsA.operation resv op -> at_dispatch resv op.
Proof.
  unfold DriverOperationsA.operation, at_dispatch, ArmStmtSA.arm_stmtSAx_for, ArmStmtSA.arm_stmtSAx.
  intros arm. intros. eapply arm; first [eassumption|eapply proj1; eassumption].
Qed.
