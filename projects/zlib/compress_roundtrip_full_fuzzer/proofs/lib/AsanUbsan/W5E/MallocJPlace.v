(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The hint-0 grant's placement answer at the grant-time machine model mo moves to the J model mm.  mo is a
   vm_grow successor of the slot's entry model mo0 (so it has mo0's reserved ledger, mmap_base and init_sp, which
   MRS gives mm too); ARTM_A at the same runtime state pins the positive maps of mo0 and mo to rt_maps, and
   maps_res_apart says they have no zero-size entry.  The two facts that MRS does not give are explicit
   premises: (M) every positive map of mo0 is a map of mm, and (K) mm's kb_thp is mo's. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.PlaceNz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5D.JInstS.
Import ListNotations.
Open Scope Z_scope.

Lemma mjp_res_apart : forall (S : rtsA) (mo : Model), ARTM_A S mo -> maps_res_apart mo.
Proof. intros S mo (_ & _ & _ & _ & H). unfold artm_sys in H. tauto. Qed.

Lemma mjp_filter_all : forall (X : word * word -> Prop) (l : list (word * word)),
  Forall (fun iv => 0 < bv_unsigned (snd iv) /\ X iv) l -> List.filter vpos l = l.
Proof.
  intros X l H. induction H as [|e l (He & _) _ IH]; [reflexivity|].
  cbn [List.filter]. unfold vpos. rewrite (proj2 (Z.ltb_lt _ _) He). rewrite IH. reflexivity.
Qed.

Lemma mjp_perm : forall (S : rtsA) (mo : Model), ARTM_A S mo -> Permutation (vm_maps (m_vmmaps mo)) (rt_maps S).
Proof.
  intros S mo HA. pose proof HA as (HP & _). pose proof (mjp_res_apart S mo HA) as R. unfold maps_res_apart in R.
  rewrite (mjp_filter_all _ _ R) in HP. exact HP.
Qed.

Lemma mjp_nz : forall (S : rtsA) (mo : Model), ARTM_A S mo -> entries_nonzero (vm_maps (m_vmmaps mo)).
Proof.
  intros S mo HA. pose proof (mjp_res_apart S mo HA) as R. unfold maps_res_apart in R. rewrite Forall_forall in R.
  intros a n Hin. exact (proj1 (R (a, n) Hin)).
Qed.

(** the move: the rule's answer at the grant-time machine model mo is its answer at the J model mm *)
Theorem mjp_place_mm : forall (S : rtsA) (mo0 mo mm : Model) (len P : Z),
  JInstS.MRS mm mo0 -> ARTM_A S mo0 -> vm_grow mo0 mo -> ARTM_A S mo ->
  (forall e, In e (vm_maps (m_vmmaps mo0)) -> 0 < bv_unsigned (snd e) -> In e (vm_maps (m_vmmaps mm))) ->
  kb_thp (m_kernel mm) = kb_thp (m_kernel mo) ->
  0 < len -> len mod page_size = 0 ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo))
    (Z_to_bv 64 0) len (Z_to_bv 64 P) = true ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm) (kb_thp (m_kernel mm))
    (Z_to_bv 64 0) len (Z_to_bv 64 P) = true.
Proof.
  intros S mo0 mo mm len P HM A0 VG A1 SUPM KT Hl Ha HPL.
  destruct VG as (FR & _ & _).
  destruct FR as (_ & _ & _ & _ & _ & _ & ERo & _ & _ & _ & EBo & ESo).
  destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & ERm & _ & _ & _ & EBm & ESm & INC & _ & _ & _ & _ & Z0).
  pose proof (mjp_perm S mo0 A0) as P0. pose proof (mjp_perm S mo A1) as P1.
  assert (P01 : Permutation (vm_maps (m_vmmaps mo0)) (vm_maps (m_vmmaps mo)))
    by exact (Permutation_trans P0 (Permutation_sym P1)).
  assert (INC' : incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mo))).
  { intros e He. exact (Permutation_in _ P01 (INC e He)). }
  assert (SUP : forall e, In e (vm_maps (m_vmmaps mo)) -> 0 < bv_unsigned (snd e) -> In e (vm_maps (m_vmmaps mm))).
  { intros e He Hp. exact (SUPM e (Permutation_in _ (Permutation_sym P01) He) Hp). }
  pose proof (place_mo_to_mm_nz (m_vmmaps mm) (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) len (Z_to_bv 64 P)
                (eq_trans ERm (eq_sym ERo)) (eq_trans EBm (eq_sym EBo)) (eq_trans ESm (eq_sym ESo))
                INC' Z0 SUP (mjp_nz S mo A1) Hl Ha) as E.
  rewrite KT, <- E. exact HPL.
Qed.
