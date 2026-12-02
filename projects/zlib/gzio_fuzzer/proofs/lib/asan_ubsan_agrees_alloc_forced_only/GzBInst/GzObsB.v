(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require GzContractsB.

Definition gnstepA (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  NodeObs.fdfs_node n = true /\ GzioNodesFO.nstep_fo n mo rsp mo' evs /\ nsafe n mo.

Lemma gnstepA_F : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> NodeObs.nstepF n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs [Hn [[H _] _]]. split; assumption. Qed.

Lemma gnstepA_fo : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> GzioNodesFO.nstep_fo n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs [_ [H _]]. exact H. Qed.

(** A refusal is spurious at [mo1] if it is at an [obsF]-equal [mo2]. *)
Lemma fs_spurious_obs : forall n mo1 mo2 rsp, NodeObs.fdfs_node n = true -> NodeObs.obsF mo1 mo2 ->
  GzioNodesFO.fs_spurious n mo2 rsp -> GzioNodesFO.fs_spurious n mo1 rsp.
Proof.
  intros n mo1 mo2 rsp Hn Ho. unfold GzioNodesFO.fs_spurious.
  destruct (GzioNodesFO.fs_node_errnos n) as [es|]; [|tauto].
  intros [Hr (rsp2 & mo2' & evs2 & Hst & Hr2)]. split; [exact Hr|].
  destruct (NodeObs.nstepF_obs n mo2 mo1 rsp2 mo2' evs2 (NodeObs.obsF_sym _ _ Ho) (conj Hn Hst))
    as (mo1' & [_ Hst1] & _).
  exists rsp2, mo1', evs2. split; assumption.
Qed.

(** At the fd / fs nodes lps's nsafe reads only the fd table and the file system. *)
Lemma nsafe_obsF : forall n mo1 mo2, NodeObs.fdfs_node n = true -> NodeObs.obsF mo1 mo2 -> nsafe n mo1 -> nsafe n mo2.
Proof.
  intros n mo1 mo2 Hn [Ef Es] H.
  destruct n; cbn [NodeObs.fdfs_node] in Hn; try discriminate Hn; cbn [nsafe] in H |- *;
    try unfold wref_errno in H |- *; try rewrite <- Ef; try rewrite <- Es; exact H.
Qed.

Lemma gA_nstep_obs : forall n mo1 mo2 rsp mo1' evs, GzContractsB.obsF mo1 mo2 -> gnstepA n mo1 rsp mo1' evs ->
  exists mo2', gnstepA n mo2 rsp mo2' evs /\ GzContractsB.obsF mo1' mo2'.
Proof.
  intros n mo1 mo2 rsp mo1' evs Ho [Hn [[Hst Hns] Hsf]].
  destruct (NodeObs.nstepF_obs n mo1 mo2 rsp mo1' evs Ho (conj Hn Hst)) as (mo2' & [_ Hst2] & Ho').
  exists mo2'. split; [| exact Ho'].
  split; [exact Hn|]. split; [split; [exact Hst2|] | exact (nsafe_obsF n mo1 mo2 Hn Ho Hsf)].
  intros Hs. apply Hns. exact (fs_spurious_obs n mo1 mo2 rsp Hn Ho Hs).
Qed.
