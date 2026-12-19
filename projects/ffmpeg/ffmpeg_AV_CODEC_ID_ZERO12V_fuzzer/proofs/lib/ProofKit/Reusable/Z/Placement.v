(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/Z/Placement.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed. *)
(* Placement and refusal predicates for anonymous mmap and mprotect, as proof-library definitions.

   These are pure functions of the model.  [vm_find_base] searches the candidate bases (one page,
   and the page-rounded end of every reserved or mapped interval) for a free, page-aligned range
   below [alloc_top]; [Lib/MmapComplete.v] proves the search complete.  The [*_refusable] tests say
   when no grant can exist: the backing budget fails, or no free range exists.  The proofs use
   them to exhibit the grant that makes a refusal spurious under [Lib/Cfg.ACFG], and to identify
   the refusals that are forced. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Mprotect.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.
Import ListNotations.
Open Scope bv_scope.

Definition vm_base_ok (h : VmMaps) (nZ : Z) (a : word) : bool :=
  (bv_unsigned a mod page_size =? 0)%Z
  && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + nZ <=? alloc_top h)%Z
  && region_free (vm_reserved h ++ vm_maps h) a (Z_to_bv 64 nZ).

Definition vm_base_candidates (h : VmMaps) : list word :=
  Z_to_bv 64 page_size
  :: map (fun iv => Z_to_bv 64 (page_round_up_Z
                      (bv_unsigned (fst iv) + bv_unsigned (snd iv))))
         (vm_reserved h ++ vm_maps h).

Definition vm_find_base (h : VmMaps) (nZ : Z) : option word :=
  List.find (vm_base_ok h nZ) (vm_base_candidates h).

Definition vm_gap_available (h : VmMaps) (nZ : Z) : bool :=
  match vm_find_base h nZ with Some _ => true | None => false end.

Lemma vm_find_base_sound : forall h nZ a,
  vm_find_base h nZ = Some a ->
  (bv_unsigned a mod page_size = 0)%Z
  /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + nZ <= alloc_top h)%Z
  /\ region_free (vm_reserved h ++ vm_maps h) a (Z_to_bv 64 nZ) = true.
Proof.
  intros h nZ a H. unfold vm_find_base in H.
  apply List.find_some in H as [_ H]. unfold vm_base_ok in H.
  apply andb_true_iff in H as [H Hfree].
  apply andb_true_iff in H as [H Htop].
  apply andb_true_iff in H as [Halign Hpos].
  apply Z.eqb_eq in Halign. apply Z.ltb_lt in Hpos. apply Z.leb_le in Htop.
  repeat split; assumption.
Qed.

Lemma vm_gap_available_find : forall h nZ,
  vm_gap_available h nZ = true -> exists a, vm_find_base h nZ = Some a.
Proof.
  intros h nZ H. unfold vm_gap_available in H.
  destruct (vm_find_base h nZ) as [a|]; [now exists a | discriminate].
Qed.

(* The errnos an arm admits: all of them when the refusal is forced, none otherwise. *)
Definition mmap_errnos_when (forced : bool) : list Z :=
  if forced then mmap_errnos else [].

(* A failed MAP_FIXED that has already torn down the old mapping is never admitted. *)
Definition mmap_destructive_errnos : list Z := [].

(* When no grant can exist, per mmap arm. *)
(* lps-new port (head LPS c7fbb82e): a non-fixed anonymous mmap is placed where Linux places it
   ([Sys.Mm.Mmap.linux_place], decided by [Checks.Placement.linux_place_b]), which depends on the
   hint and the kernel's THP setting; "a grant exists" is that placement existing (plus the budget).
   [vm_find_base]/[vm_gap_available] above are kept for the reservation-free proofs that still use
   them, but no longer decide a refusal. *)
Definition place_avail (m : Model) (hint : word) (nZ : Z) : bool :=
  match Placement.linux_place_b (m_vmmaps m) (kb_thp (m_kernel m)) hint nZ with
  | Some _ => true | None => false end.

Definition mmap_grant_refusable (flags hint : word) (m : Model) (nZ : Z) : bool :=
  negb (mmap_noreserve_backed_ok flags m nZ)
  || negb (place_avail m hint nZ).

Definition mmap_reserve_refusable (hint : word) (m : Model) (nZ : Z) : bool :=
  negb (place_avail m hint nZ).

Definition mmap_fixed_fresh_refusable (flags : word) (m : Model) (nZ : Z) : bool :=
  negb (mmap_noreserve_backed_ok flags m nZ).

Definition mmap_fixed_commit_refusable (flags : word) (m : Model) (addr n : word) : bool :=
  negb (mmap_fixed_rw_budget_ok flags m addr n).

Definition mmap_fixed_span_refusable (flags : word) (m : Model) (addr n : word) : bool :=
  negb (mmap_fixed_rw_span_budget_ok flags m addr n).

Definition mprotect_errnos_when (forced : bool) : list Z :=
  if forced then mprotect_errnos else [].

Definition mprotect_refusable (m : Model) (addr n : word) : bool :=
  negb (mprotect_budget_ok m addr n).
