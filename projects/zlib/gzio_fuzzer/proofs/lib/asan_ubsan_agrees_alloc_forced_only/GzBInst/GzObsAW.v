(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require GzObsB.

Definition gnstepAW (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  NodeObs.fdfs_node n = true /\ nstep n mo rsp mo' evs /\ nsafe n mo.

Lemma gnstepA_AW : forall n mo rsp mo' evs, GzBInst.GzObsB.gnstepA n mo rsp mo' evs -> gnstepAW n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs [Hn [[H _] Hs]]. split; [exact Hn| split; assumption]. Qed.

Lemma gAW_nstep_obs : forall n mo1 mo2 rsp mo1' evs, GzB.GzContractsB.obsF mo1 mo2 -> gnstepAW n mo1 rsp mo1' evs ->
  exists mo2', gnstepAW n mo2 rsp mo2' evs /\ GzB.GzContractsB.obsF mo1' mo2'.
Proof.
  intros n mo1 mo2 rsp mo1' evs Ho [Hn [Hst Hsf]].
  destruct (GzA.NodeObs.nstepF_obs n mo1 mo2 rsp mo1' evs Ho (conj Hn Hst)) as (mo2' & [_ Hst2] & Ho').
  exists mo2'. split; [| exact Ho']. split; [exact Hn|].
  split; [exact Hst2| exact (GzBInst.GzObsB.nsafe_obsF n mo1 mo2 Hn Ho Hsf)].
Qed.

Lemma gAW_obs_fdfs : forall mo1 mo2, GzB.GzContractsB.obsF mo1 mo2 -> m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Proof. intros mo1 mo2 H. exact H. Qed.
