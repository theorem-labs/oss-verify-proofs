(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_vmkeep.v, from W5A md5                                  *)
(*                         (v2, on             's RT_vmgrow r2), FREE of the RT frame: FREE's model-predicate class, on
   top of option (A)'s rt_frame and MALLOC (B)'s RT_vmgrow.        's MRS r3 compares the model's charge with the
   machine's charge over the model's OWN entries (charge_on), entry by entry, so FREE's twin needs a per-entry class:
     vm_keep mo mo' := the RT frame is kept, no entry kept from mo loses charge (RT_vmgrow.ent_charge), and every
                       new entry is charged at least its size (the same form as vm_alloc r2's new-entry clause).
   - [kept_charge mo0]: the twin's predicate (no entry of mo0 still present has lost charge); vm_keep keeps it.
   - [fdfs_vmkeep]: (A)'s fdfs_only implies the class.
   - [vmgrow_keep] / [vmkeep_vmgrow]: every vm_grow step is a vm_keep step (vm_alloc r2), so FREE's walk calls
     MALLOC's V nodes (fixed_commit_okV, refill_revc) as they are.
   - [mdl_munmap_keep]: lps munmap is a vm_keep step (map_remove adds no entry; the no-access and lazy cuts shrink).
                           (the vm_grow REPLACE,           s2): RT_vmgrow r2's vm_grow has a third conjunct
   (vm_shkeep), so vmgrow_keep's intro pattern names it [_]; no statement changes. *)
From Stdlib Require Import ZArith List Bool Lia.
From stdpp Require Import base decidable.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS Asan.Lib.NodesA_mm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frameB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
Import ListNotations.
Open Scope Z_scope.

Definition vm_keep (mo mo' : Model) : Prop :=
  rt_frame mo mo'
  /\ (forall e, In e (vm_maps (m_vmmaps mo)) -> In e (vm_maps (m_vmmaps mo')) -> ent_charge mo e <= ent_charge mo' e)
  /\ (forall e, In e (vm_maps (m_vmmaps mo')) -> ~ In e (vm_maps (m_vmmaps mo)) -> bv_unsigned (snd e) <= ent_charge mo' e).

Definition vmkeep_stable (PMc : Model -> Prop) : Prop :=
  forall mo mo', vm_keep mo mo' -> PMc mo -> PMc mo'.

Lemma fdfs_vmkeep : forall PMc, fdfs_only PMc -> vmkeep_stable PMc.
Proof. intros PMc H mo mo' (HF & _) Hp. exact (H mo mo' HF Hp). Qed.

(** an entry's charge is at most its size *)
Lemma ent_charge_le_size : forall m e, iv_wf e -> ent_charge m e <= bv_unsigned (snd e).
Proof.
  intros m e We. unfold ent_charge. rewrite <- maps_subtract_all_app_cuts.
  destruct (live_msa (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) [e] (ivs_wf_cons e [] We ivs_wf_nil)) as [Hl _].
  rewrite Hl.
  eapply Z.le_trans; [apply (sum_count_mono _ (fun _ => true)); intros; reflexivity|].
  rewrite <- live_bytes_sum_count. destruct e as [a s]. cbn [live_bytes snd fst]. lia.
Qed.

(** the twin's predicate *)
Definition kept_charge (mo0 mo : Model) : Prop :=
  forall e, In e (vm_maps (m_vmmaps mo0)) -> In e (vm_maps (m_vmmaps mo)) -> ent_charge mo0 e <= ent_charge mo e.

Lemma kept_charge_refl : forall mo0, kept_charge mo0 mo0.
Proof. intros mo0 e _ _. apply Z.le_refl. Qed.

Lemma kept_charge_stable : forall mo0, ivs_wf (vm_maps (m_vmmaps mo0)) -> vmkeep_stable (kept_charge mo0).
Proof.
  intros mo0 W0 mo mo' (_ & K & N) H e He0 He'.
  destruct (in_dec (fun x y : word * word => decide (x = y)) e (vm_maps (m_vmmaps mo))) as [Hm|Hm].
  - eapply Z.le_trans; [exact (H e He0 Hm) | exact (K e Hm He')].
  - eapply Z.le_trans; [apply ent_charge_le_size; exact (W0 e He0) | exact (N e He' Hm)].
Qed.

Lemma kept_charge_mat : forall mo0, mat_stable (kept_charge mo0).
Proof. intros mo0 mo mo' Hs H. unfold same_but_materialized in Hs. rewrite Hs. exact H. Qed.

(** every vm_grow step (vm_alloc r2) is a vm_keep step *)
Lemma vmgrow_keep : forall mo mo', vm_grow mo mo' -> vm_keep mo mo'.
Proof.
  intros mo mo' (HF & ((l & L & N) & C) & _). split; [exact HF|]. split.
  - intros e He _. exact (C e He).
  - intros e He' Hn. rewrite L in He'. apply in_app_or in He' as [He'|He']; [exact (N e He')|].
    exfalso. exact (Hn He').
Qed.

Lemma vmkeep_vmgrow : forall PMc, vmkeep_stable PMc -> vmgrow_stable PMc.
Proof. intros PMc H mo mo' Hg Hp. exact (H mo mo' (vmgrow_keep mo mo' Hg) Hp). Qed.

(** ** lps munmap is a vm_keep step *)

Lemma in_map_remove : forall l a e, In e (map_remove l a) -> In e l.
Proof. intros l a e H. unfold map_remove in H. apply filter_In in H. exact (proj1 H). Qed.

Section Munmap.
Variables (mo : Model) (a n : word).

Lemma mdl_munmap_keep : model_ivs_wf mo -> vm_keep mo (mdl_munmap mo a n).
Proof.
  intros (WM & WN & WL & _).
  split; [exact (mdl_munmap_frame mo a n)|]. split.
  - intros e He _. pose proof (WM e He) as We.
    unfold ent_charge. rewrite <- !maps_subtract_all_app_cuts.
    destruct (live_msa (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) [e] (ivs_wf_cons e [] We ivs_wf_nil)) as [L0 _].
    destruct (live_msa (vm_noaccess (m_vmmaps (mdl_munmap mo a n)) ++ m_vm_lazy (mdl_munmap mo a n)) [e]
                (ivs_wf_cons e [] We ivs_wf_nil)) as [L1 _].
    rewrite L0, L1, mdl_munmap_vmmaps, mdl_munmap_lazy. cbn [vm_noaccess].
    pose proof (bv_unsigned_in_range 64 n) as Rn.
    destruct (maps_subtract_sem (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) WN
                ltac:(lia)) as (_ & _ & CN).
    destruct (maps_subtract_sem (m_vm_lazy mo) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) WL ltac:(lia))
      as (_ & _ & CL).
    apply sum_count_mono. intros x Hx. rewrite covered_app in *. rewrite CN, CL.
    destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x),
      (in_rng (bv_unsigned a) (bv_unsigned a + bv_unsigned n) x); cbn in *; congruence.
  - intros e He' Hn. exfalso. apply Hn. rewrite mdl_munmap_vmmaps in He'. cbn [vm_maps] in He'.
    exact (in_map_remove _ _ _ He').
Qed.

End Munmap.
