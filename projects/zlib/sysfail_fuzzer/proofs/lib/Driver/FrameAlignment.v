(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
Module A.
Lemma fake_frame_aligned {rc : runConstT} L RNG st LB m c F n :
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L RNG st LB m ->
  In (ABase.mkABlock (ABase.ABFake c) F n) LB -> (F mod 64 = 0)%Z.
Proof.
  intros H IN. rewrite AInstanceFSA.AI_SA_E in H. destruct H as (_ & _ & _ & HF).
  exact (proj1 (proj2 (proj2 (proj2 (AFake_iface.afake_lb L LB m c F n HF IN))))).
Qed.

Lemma arm_frame_aligned {rc : runConstT} LR HP F FB RNG d s m c :
  ArmStmtSA.MemInvAc LR HP AInstanceFSA.AI_SA (ArmStmtSA.arm_ctxA F FB) RNG d s m c ->
  (FB mod 64 = 0)%Z.
Proof.
  intros (la & lb & er & _ & _ & _ & _ & _ & HEAP & _).
  eapply (fake_frame_aligned _ _ _ _ _ _ _ _ HEAP).
  apply in_or_app. right. left. reflexivity.
Qed.
End A.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
Module AU.
Lemma fake_frame_aligned {rc : runConstT} L RNG st LB m c F n :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L RNG st LB m ->
  In (ABase.mkABlock (ABase.ABFake c) F n) LB -> (F mod 64 = 0)%Z.
Proof.
  intros H IN. rewrite AInstanceFSAU.AI_SA_E in H. destruct H as (_ & _ & _ & HF).
  exact (proj1 (proj2 (proj2 (proj2 (AFake_iface.afake_lb L LB m c F n HF IN))))).
Qed.

Lemma arm_frame_aligned {rc : runConstT} LR HP F FB RNG d s m c :
  ArmStmtSAU.MemInvAc LR HP AInstanceFSAU.AI_SA (ArmStmtSAU.arm_ctxA F FB) RNG d s m c ->
  (FB mod 64 = 0)%Z.
Proof.
  intros (la & lb & er & _ & _ & _ & _ & _ & HEAP & _).
  eapply (fake_frame_aligned _ _ _ _ _ _ _ _ HEAP).
  apply in_or_app. right. left. reflexivity.
Qed.
End AU.
