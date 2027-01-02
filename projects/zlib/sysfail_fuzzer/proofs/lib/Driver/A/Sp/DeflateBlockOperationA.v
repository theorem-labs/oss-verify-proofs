(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA.

 
Definition at_dispatch {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  ltac:(let T := eval cbv beta delta [DriverStackOperationA.at_dispatch ArmStmtSA.arm_stmtSAx_for] in
          (DriverStackOperationA.at_dispatch resv op) in
        let abstracted := eval pattern ArmStmtSA.arm_roomA in T in
        lazymatch abstracted with ?body _ =>
          exact (body (fun d => ArmStmtSA.arm_roomA d /\ BlkDef.dblk d))
        end).

Lemma of_operation {rc : runConstT} resv op :
  DriverStackOperationA.at_dispatch resv op -> at_dispatch resv op.
Proof.
  unfold at_dispatch, DriverStackOperationA.at_dispatch, ArmStmtSA.arm_stmtSAx_for.
  intros run. intros. eapply run; first [eassumption | eapply proj1; eassumption].
Qed.
