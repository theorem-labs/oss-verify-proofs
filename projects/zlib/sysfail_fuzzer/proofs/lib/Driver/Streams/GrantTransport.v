(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.

Lemma equivalent_execution {N R} segs at_node step (x y : itree N R) :
  ZKillPendT.teq x y -> forall ranges post ms,
  @implF N segs at_node step R ranges x post ms -> @implF N segs at_node step R ranges y post ms.
Proof.
  intro H. induction H as [r|n k k' H IH]; intros ranges post ms run.
  - exact run.
  - cbn in run |- *. eapply evtF_mono; [exact run|]. intros s [AT K]. split; [exact AT|].
    intros reply next grow. apply IH. exact (K reply next grow).
Qed.
