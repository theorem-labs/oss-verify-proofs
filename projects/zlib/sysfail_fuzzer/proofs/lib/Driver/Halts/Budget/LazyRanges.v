(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs.
From LinuxProcessSemantics.Common Require Import WfInvariant.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint NoaccessOwned.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import
  Prelude Mm.Mmap Mm.Mremap Mm.Mprotect Mm.Madvise.
Import ListNotations.
Local Open Scope Z_scope.

Definition nonempty (rs : list (word * word)) := forall a n, In (a,n) rs -> 0 < bv_unsigned n.

Lemma nonempty_interior a n : nonempty (lazy_interior a n).
Proof.
  intros b sz. unfold lazy_interior. cbv zeta.
  set (alo := bv_unsigned a). set (wid := bv_unsigned n).
  set (l := (alo + page_size - 1) / page_size * page_size).
  set (h := (alo + wid) / page_size * page_size).
  pose proof (pup_ge alo) as Ll. change (alo <= l) in Ll.
  pose proof (word_range a) as Ra. pose proof (word_range n) as Rn.
  fold alo in Ra. fold wid in Rn. clearbody alo wid.
  pose proof (proj1 (pfloor_bounds (alo+wid) ltac:(lia))) as Hh.
  change (h <= alo + wid) in Hh. clearbody l h.
  destruct (Z.ltb_spec l h); [|contradiction]. intros [[= <- <-]|[]].
  rewrite u64 by lia. lia.
Qed.

Lemma nonempty_subtract l lo hi : nonempty l -> nonempty (maps_subtract l lo hi).
Proof.
  intros NZ. induction l as [|[a sz] tail IH]; intros b w Hin; [contradiction|].
  cbn [maps_subtract] in Hin. apply in_app_or in Hin as [Hin|Hin].
  - assert (Hs : 0 < bv_unsigned sz) by (apply (NZ a sz); left; reflexivity).
    pose proof (word_range sz) as Rs. unfold iv_subtract in Hin. apply in_app_or in Hin as [Hin|Hin].
    + destruct (Z.ltb_spec (bv_unsigned a) lo); [|contradiction]. destruct Hin as [[= <- <-]|[]].
      rewrite u64 by lia. lia.
    + destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [|contradiction].
      destruct Hin as [[= <- <-]|[]]. rewrite u64 by lia. lia.
  - apply (IH ltac:(intros x k H; apply (NZ x k); now right) b w Hin).
Qed.

Lemma nonempty_app l r : nonempty l -> nonempty r -> nonempty (l++r).
Proof. intros L R a n H. apply in_app_or in H as [H|H]; [exact (L a n H)|exact (R a n H)]. Qed.

Lemma nonempty_forget lo hi m : LZ_NZ m -> LZ_NZ (vm_forget_range lo hi m).
Proof. exact (nonempty_subtract (m_vm_lazy m) lo hi). Qed.

Lemma nonempty_forget_many cuts m : LZ_NZ m -> LZ_NZ (forget_vm_ranges cuts m).
Proof. revert m. induction cuts as [|[a n] cuts IH]; intros m H; [exact H|apply IH; apply nonempty_forget; exact H]. Qed.

Lemma nonempty_backing flags a n m : LZ_NZ m -> LZ_NZ (with_mmap_backing flags a n m).
Proof.
  intros H. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); [|exact H].
  apply nonempty_app; [apply nonempty_interior|exact H].
Qed.

Lemma nonempty_mremap m old old_n dst new_n :
  LZ_NZ m -> LZ_NZ (mremap_model_next m old old_n dst new_n).
Proof.
  intros H. unfold mremap_model_next, vm_resize_backing.
  destruct (mremap_source_lazy_b m old old_n).
  - apply nonempty_app; [apply nonempty_interior|]. now apply nonempty_subtract, nonempty_subtract.
  - now apply nonempty_subtract, nonempty_subtract.
Qed.
