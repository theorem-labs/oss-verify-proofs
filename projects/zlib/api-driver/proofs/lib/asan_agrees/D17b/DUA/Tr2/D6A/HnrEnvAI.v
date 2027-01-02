(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* mmap-port (hnr_env_a at the instance, r0           ;           item 3, note henv-plan       ):          's
   D6A/HnrEnvA.hnr_env_a holds for AInstanceF.AI_of. AHEAP_P carries both facts the law asks, as ARep.athread's last two
   conjuncts (AsanThread::fake_stack_, ThreadA.thread_hnrA's cell; the stack's shadow above ATOP, writable), so the
   instance meets it by projection. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ThreadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require HnrEnvA.

Section HnrEnvAI.
Context {rc : runConstT}.

Theorem hnr_env_AI_of : forall FREE, HnrEnvA.hnr_env_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
Proof.
  intros FREE L RNG st LB m H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
  destruct H as (_ & _ & (X & AR & _) & _).
  destruct AR as (_ & _ & _ & THR & _).
  destruct THR as (_ & _ & _ & _ & _ & _ & (fs & TF1 & TF2) & TSH).
  split; [exists fs; split; [exact TF1| exact TF2]| exact TSH].
Qed.
End HnrEnvAI.
