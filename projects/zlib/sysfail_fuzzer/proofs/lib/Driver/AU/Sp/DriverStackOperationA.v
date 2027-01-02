(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA DriverCallerFrameA DriverOperationsA.

Definition at_dispatch {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  ltac:(let T := eval unfold DriverOperationsA.operation, ArmStmtSAU.arm_stmtSAUx in
          (DriverOperationsA.operation resv op) in
        let abstracted := eval pattern ArmStmtSAU.dframeA, ArmStmtSAU.gz_roomSAU in T in
        lazymatch abstracted with ?body _ _ =>
          exact (body (fun F FB lo mid sv m => ArmStmtSAU.dframeA F FB lo mid sv m
                      /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_arm F sv m)
                    (fun d => ArmStmtSAU.gz_roomSAU d /\ SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d))))
        end).

Lemma at_dispatch_of {rc : runConstT} resv op :
  DriverOperationsA.operation resv op -> at_dispatch resv op.
Proof. unfold at_dispatch, DriverOperationsA.operation, ArmStmtSAU.arm_stmtSAUx. intros arm. intros. eapply arm; first [eassumption|eapply proj1; eassumption]. Qed.
