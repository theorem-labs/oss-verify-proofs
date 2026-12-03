(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS SysAbsentOk DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require compressBound_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU
  SAU_A00_proof SAU_A32_proof ChecksumOperationAU CoreCallsAU.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Definition operation {rc:runConstT} resv k :=
  ArmStmtSAU.arm_stmtSAUx resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI DriverRuntimeKitA.kit k.

Definition at_dispatch {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  ltac:(let T := eval unfold operation, ArmStmtSAU.arm_stmtSAUx in
          (operation resv op) in
        let abstracted := eval pattern ArmStmtSAU.dframeA, ArmStmtSAU.gz_roomSAU in T in
        lazymatch abstracted with ?body _ _ =>
          exact (body (fun F FB lo mid sv m => ArmStmtSAU.dframeA F FB lo mid sv m
                      /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_arm F sv m)
                    (fun d => ArmStmtSAU.gz_roomSAU d /\ SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d))))
        end).

Lemma at_dispatch_of {rc : runConstT} resv op :
  operation resv op -> at_dispatch resv op.
Proof. unfold at_dispatch, operation, ArmStmtSAU.arm_stmtSAUx. intros arm. intros. eapply arm; first [eassumption|eapply proj1; eassumption]. Qed.

Section Arms.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Ltac calls := first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|exact DriverAstrCallsAU.note
  |exact DriverAstrCallsAU.literal|exact DriverAstrCallsAU.report|exact DriverAstrCallsAU.stage|reflexivity].

Lemma compress_bound : operation resv 0%N.
Proof. apply SAU_A00_proof.SAU_A00_proof;first [calls|exact compressBound_siteSA_proof.compressBound_siteSA]. Qed.
Lemma checksum : operation resv 26%N.
Proof. apply ChecksumOperationAU.SAU_A26_proof;calls. Qed.
Lemma stat : operation resv 32%N.
Proof. apply SAU_A32_proof.sa32_arm;calls. Qed.
End Arms.
