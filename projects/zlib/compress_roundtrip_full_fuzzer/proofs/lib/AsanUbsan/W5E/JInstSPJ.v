(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The package [mr_pcl] of the cps stretch P-forms at the relation [MRSp] (B tree).  NEW.

    Base relation MB := MRS (closed under vm_grow and under materialization; it contains MRSp).  The ghost law is
    MRSp_artm_same at the end state, reached by ARTM transfer.  It needs (K), that ARTM at one runtime state pins the
    config's kb_thp; [artm_kb] states it, and here it is a PREMISE.  [mr_pcl_MRSp] holds at every runtime signature
    whose ARTM is ARTM_A at a projection of its state.  [mr_pcl_MRS]: the package at MRS itself, from its closure. *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.JInstSPA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MrsVmgrowA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtJMcpsPB.
Import ListNotations.
Open Scope Z_scope.

(** (K) at a runtime signature: two models with ARTM at one state have the same kb_thp *)
Definition artm_kb (RT : rt_sig) : Prop :=
  forall (Σ : rts RT) mo mo', ARTM RT Σ mo -> ARTM RT Σ mo' -> kb_thp (m_kernel mo') = kb_thp (m_kernel mo).

Lemma MRSp_MRS_vmgrow : forall mo0, vmgrow_stable (fun mo => forall mm, MRSp mm mo0 -> MRS mm mo).
Proof. intros mo0 mo mo' G P mm H0. exact (MRS_vmgrow mm mo mo' (P mm H0) G). Qed.

Lemma MRSp_ghostA : forall (RT : rt_sig) (prj : rts RT -> rtsA),
  (forall Σ mo, ARTM RT Σ mo -> ARTM_A (prj Σ) mo) -> artm_kb RT ->
  forall mm mo mo' (Σ Σ' : rts RT), MRSp mm mo -> MRS mm mo' -> ARTM RT Σ mo -> ARTM RT Σ' mo' ->
  (forall m, ARTM RT Σ m -> ARTM RT Σ' m) -> MRSp mm mo'.
Proof.
  intros RT prj PRJ KB mm mo mo' Σ Σ' HP H' A0 A1 TR.
  pose proof (TR mo A0) as A0'.
  exact (MRSp_artm_same mm mo mo' (prj Σ') (prj Σ') HP H' (KB Σ' mo mo' A0' A1) (PRJ Σ' mo A0') (PRJ Σ' mo' A1) eq_refl).
Qed.

Theorem mr_pcl_MRSp : forall (RT : rt_sig) (prj : rts RT -> rtsA),
  (forall Σ mo, ARTM RT Σ mo -> ARTM_A (prj Σ) mo) -> artm_kb RT -> mr_pcl vmgrow_stable MRSp RT.
Proof.
  intros RT prj PRJ KB. exists MRS. split; [exact MRSp_MRS_vmgrow|]. split; [exact MRS_mat|].
  split; [exact MRSp_MRS|]. exact (MRSp_ghostA RT prj PRJ KB).
Qed.

Corollary mr_pcl_MRS : forall RT : rt_sig, mr_pcl vmgrow_stable MRS RT.
Proof. intros RT. exact (mr_pcl_cl vmgrow_stable MRS RT MR_clV_MRS MRS_mat). Qed.
