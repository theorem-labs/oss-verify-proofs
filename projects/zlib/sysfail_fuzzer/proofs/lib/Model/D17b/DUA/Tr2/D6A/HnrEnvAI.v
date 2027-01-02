(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import ThreadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require HnrEnvA.

Section HnrEnvAI.
Context {rc : runConstT}.

Theorem hnr_env_AI_of : forall FREE, HnrEnvA.hnr_env_a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
Proof.
  intros FREE L RNG st LB m H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
  destruct H as (_ & _ & (X & AR & _) & _).
  destruct AR as (_ & _ & _ & THR & _).
  destruct THR as (_ & _ & _ & _ & _ & _ & (fs & TF1 & TF2) & TSH).
  split; [exists fs; split; [exact TF1| exact TF2]| exact TSH].
Qed.
End HnrEnvAI.
