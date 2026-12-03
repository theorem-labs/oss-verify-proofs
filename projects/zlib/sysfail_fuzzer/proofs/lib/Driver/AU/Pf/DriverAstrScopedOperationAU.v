(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU.

Definition at_dispatch {rc : runConstT} (resv : list (Z * Z))
    (scope : list (DslState.handle DslZlibS.zobj) -> Prop) (k : N) : Prop :=
  ltac:(let T := eval cbv beta delta [DriverAstrOperationsAU.at_dispatch] in
      (DriverAstrOperationsAU.at_dispatch resv k) in
    let body := eval pattern ArmStmtSAU.arm_roomA in T in
    lazymatch body with ?op _ =>
      exact (op (fun d => ArmStmtSAU.arm_roomA d /\ scope (DState.d_h d)))
    end).
Lemma of_operation {rc:runConstT} resv scope k :
  DriverAstrOperationsAU.at_dispatch resv k -> at_dispatch resv scope k.
Proof.
  unfold at_dispatch,DriverAstrOperationsAU.at_dispatch.
  intros arm. intros. eapply arm; first [eassumption|eapply proj1;eassumption].
Qed.

Lemma strengthen {rc:runConstT} resv (strong weak : list (DslState.handle DslZlibS.zobj) -> Prop) k :
  (forall hs, strong hs -> weak hs) -> at_dispatch resv weak k -> at_dispatch resv strong k.
Proof.
  unfold at_dispatch. intros implies arm. intros. eapply arm; first [eassumption |
    split; [eapply proj1;eassumption | apply implies;eapply proj2;eassumption]].
Qed.
