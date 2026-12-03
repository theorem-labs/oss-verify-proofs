(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA.

Definition at_dispatch {rc : runConstT} (resv : list (Z * Z))
    (scope : list (DslState.handle DslZlibS.zobj) -> Prop) (k : N) : Prop :=
  ltac:(let T := eval cbv beta delta [DriverStackOperationA.at_dispatch ArmStmtSA.arm_stmtSAx_for] in
      (DriverStackOperationA.at_dispatch resv k) in
    let body := eval pattern ArmStmtSA.arm_roomA in T in
    lazymatch body with ?op _ =>
      exact (op (fun d => ArmStmtSA.arm_roomA d /\ scope (DState.d_h d)))
    end).
Lemma of_operation {rc:runConstT} resv scope k :
  DriverStackOperationA.at_dispatch resv k -> at_dispatch resv scope k.
Proof.
  unfold at_dispatch,DriverStackOperationA.at_dispatch,ArmStmtSA.arm_stmtSAx_for.
  intros arm. intros. eapply arm; first [eassumption|eapply proj1;eassumption].
Qed.

Lemma strengthen {rc:runConstT} resv (strong weak : list (DslState.handle DslZlibS.zobj) -> Prop) k :
  (forall hs, strong hs -> weak hs) -> at_dispatch resv weak k -> at_dispatch resv strong k.
Proof.
  unfold at_dispatch. intros implies arm. intros. eapply arm; first [eassumption |
    split; [eapply proj1;eassumption | apply implies;eapply proj2;eassumption]].
Qed.
