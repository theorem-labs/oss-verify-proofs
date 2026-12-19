(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.

Definition step (run : execution) (start : machine_state) (K : machine_state -> Prop) :=
  forall Q, (forall ms, K ms -> run Q ms) -> run Q start.

Lemma mono run start P Q : step run start P -> (forall ms, P ms -> Q ms) -> step run start Q.
Proof. intros H Imp Final K. apply H. intros ms V. apply K, Imp, V. Qed.
