(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.JInstSPA — (M) of                  re-made at a slot's end from the RT ghost (B tree; the A twin is             ).             
      NEW.  The config's POSITIVE maps are the ghost's [rt_maps] (W5B/A/RT_rep.ARTM_A's first conjunct, a Permutation
      of [List.filter vpos]), so the model keeps (M) when every map of the end ghost is a map of the start ghost or one
      of the end model's: [MRSp_artm].  [MRSp_artm_same]: the ghost's map list and the model are unchanged (a stretch
      that makes no map).  Only ARTM_A's FIRST conjunct is read, so a conjunct added later (ARTM2) changes no proof. *)
From Stdlib Require Import ZArith List Lia Permutation Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstSP.
Import ListNotations.
Open Scope Z_scope.

Lemma artm_pos_rt : forall (Σ : rtsA) mo e, ARTM_A Σ mo -> In e (vm_maps (m_vmmaps mo)) ->
  0 < bv_unsigned (snd e) -> In e (rt_maps Σ).
Proof.
  intros Σ mo e (HP & _) He Hp. eapply Permutation_in; [exact HP|]. apply filter_In. split; [exact He|].
  unfold vpos. apply Z.ltb_lt. exact Hp.
Qed.

Lemma artm_rt_pos : forall (Σ : rtsA) mo e, ARTM_A Σ mo -> In e (rt_maps Σ) ->
  In e (vm_maps (m_vmmaps mo)) /\ 0 < bv_unsigned (snd e).
Proof.
  intros Σ mo e (HP & _) He.
  assert (X : In e (List.filter vpos (vm_maps (m_vmmaps mo))))
    by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact He]).
  apply filter_In in X as (X & Hv). split; [exact X|]. unfold vpos in Hv. apply Z.ltb_lt. exact Hv.
Qed.

(** the slot end: MRS at the end, the kernels kept, ARTM_A at both ends, the model's entries kept, and every map of the
    end ghost a map of the start ghost or of the end model *)
Lemma MRSp_artm : forall mm mo mm' mo' (Σ Σ' : rtsA), MRSp mm mo -> MRS mm' mo' ->
  m_kernel mm' = m_kernel mm -> kb_thp (m_kernel mo') = kb_thp (m_kernel mo) ->
  ARTM_A Σ mo -> ARTM_A Σ' mo' -> incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mm')) ->
  (forall e, In e (rt_maps Σ') -> In e (rt_maps Σ) \/ In e (vm_maps (m_vmmaps mm'))) ->
  MRSp mm' mo'.
Proof.
  intros mm mo mm' mo' Σ Σ' HP H' Km Ko A0 A1 INC RT.
  apply (MRSp_step mm mo mm' mo' HP H' Km Ko INC).
  intros e He Hp. destruct (RT e (artm_pos_rt Σ' mo' e A1 He Hp)) as [Hr|Hm]; [|right; exact Hm].
  left. exact (proj1 (artm_rt_pos Σ mo e A0 Hr)).
Qed.

(** a stretch that makes no map: the ghost's map list and the model are unchanged *)
Corollary MRSp_artm_same : forall mm mo mo' (Σ Σ' : rtsA), MRSp mm mo -> MRS mm mo' ->
  kb_thp (m_kernel mo') = kb_thp (m_kernel mo) -> ARTM_A Σ mo -> ARTM_A Σ' mo' -> rt_maps Σ' = rt_maps Σ ->
  MRSp mm mo'.
Proof.
  intros mm mo mo' Σ Σ' HP H' Ko A0 A1 E.
  apply (MRSp_artm mm mo mm mo' Σ Σ' HP H' eq_refl Ko A0 A1 (incl_refl _)).
  intros e He. left. rewrite <- E. exact He.
Qed.
