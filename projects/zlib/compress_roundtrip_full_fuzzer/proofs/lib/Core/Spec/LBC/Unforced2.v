(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.Unforced2 — the gap and budget facts of Spec/Unforced at a 2^33 live budget (pc-inflate,           ;
                s1, the count-based LB copy). NEW. Live's Spec/Unforced is untouched.

    Live's gk_gap bounds the map count by live / 4096 and needs live <= KLIM = 2^30. Here the scan starts at FLOOR2
    = 2^35 (above the brk region), and the request nZ splits two ways:
    - nZ <= SMALL2 (2^25): bytes alone. Every map is at least a page, so the maps live at FLOOR2 number at most
      live / 4096 <= 2^21, and 2^21 * 2^25 fits below the ceiling;
    - otherwise the count: kcnt (the maps ending above FLOOR2) + 1 <= NMAX2 = 16000 and nZ <= RMAX2 = KLIM2 = 2^33:
      15999 * 2^33 still fits between FLOOR2 and the lowest ceiling 0x7fff7f800000.
    The commit budget uses LIM2 = KLIM2 + SMALLREQ <= vm_limit in place of GK's KLIM + SMALLREQ. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog ubsan_halts.Spec.KInv Core.Spec.KStep Core.Spec.Relim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.P04.Mmap Core.FO.P04.Mprotect
  Core.FO.P04.MmapComplete.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition KLIM2 : Z := 2 ^ 33.
Definition LIM2 : Z := KLIM2 + SMALLREQ.
Definition FLOOR2 : Z := 2 ^ 35.
Definition SMALL2 : Z := 2 ^ 25.
Definition NMAX2 : Z := 16000.
Definition RMAX2 : Z := KLIM2.

(** the maps that end above FLOOR2 *)
Definition kcnt (l : list (word * word)) : Z := Z.of_nat (length (List.filter (live_at FLOOR2) l)).

Lemma live_bytes_filter_le : forall f l, live_bytes (List.filter f l) <= live_bytes l.
Proof.
  intros f l. induction l as [|[b s] l IH]; cbn; [lia|].
  pose proof (bv_unsigned_in_range 64 s). destruct (f (b, s)); cbn; lia.
Qed.

Lemma gap_weight_filter_mono2 : forall nZ c c' l, 0 <= nZ -> c <= c' ->
  gap_weight nZ (List.filter (live_at c') l) <= gap_weight nZ (List.filter (live_at c) l).
Proof.
  intros nZ c c' l HnZ Hcc. induction l as [|[b s] l IH]; cbn [List.filter]; [lia|].
  pose proof (bv_unsigned_in_range 64 s) as Rs.
  destruct (live_at c' (b, s)) eqn:E1.
  - assert (E2 : live_at c (b, s) = true).
    { unfold live_at in *. cbn [fst snd] in *. apply Z.ltb_lt in E1. apply Z.ltb_lt. lia. }
    rewrite E2. cbn [gap_weight]. lia.
  - destruct (live_at c (b, s)); cbn [gap_weight]; lia.
Qed.

(* An anonymous grant answers Linux's placement (Checks/Placement.linux_place), so the conclusion is that
   placement, for every thp and hint.  The gap is searched in the bottom-up window
   [max FLOOR2 task_unmapped_base, alloc_top), clear of vm_maps and of the vDSO pair (KInv.resv_top: every
   other reserved range ends at or below start_brk, and start_brk lies below the window); the pair adds at
   most 20 pages and two slots to the weight. *)
Lemma gk2_gap : forall {CE : Ceiling} L pbrk mo nZ,
  KL L pbrk mo -> GK (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < nZ -> nZ mod page_size = 0 ->
  (nZ <= SMALL2 \/ (kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 /\ nZ <= RMAX2)) ->
  forall thp hint, exists a, LMm.linux_place (m_vmmaps mo) thp hint nZ a.
Proof.
  intros CE L pbrk mo nZ HK (G1 & G2 & G3) Hlive HnZ HnAl Hreq.
  unfold kcnt in Hreq.
  set (h := m_vmmaps mo) in *.
  pose proof (kl_top _ _ _ HK) as Htop. fold h in Htop.
  set (Lf := List.filter (live_at FLOOR2) (vm_maps h)) in *.
  assert (G1f : forall e, In e Lf -> PGSZ <= bv_unsigned (snd e)).
  { intros e He. apply filter_In in He as [He _]. exact (G1 e He). }
  pose proof (count_le_live Lf G1f) as Hcnt.
  pose proof (live_bytes_filter_le (live_at FLOOR2) (vm_maps h)) as HLf. fold Lf in HLf.
  unfold vm_live_bytes in Hlive.
  set (N := Z.of_nat (length Lf)) in *.
  set (LV := live_bytes Lf) in *.
  pose proof (live_bytes_nonneg Lf) as HLV. fold LV in HLV.
  ceil_bounds.
  set (V := vdso_reserved (m_kernel mo) (vdso_top h)) in *.
  assert (HgV : gap_weight nZ V <= 20 * 4096 + 2 * (nZ + 4095)).
  { unfold V, vdso_reserved. destruct (_ <? page_size)%Z; cbn [gap_weight]; [lia|].
    pose proof (vdso_text_pages_pos (m_kernel mo)). pose proof (vdso_text_pages_le (m_kernel mo)).
    unfold vdso_vvar_pages, page_size in *. rewrite !u64_lit' by lia. lia. }
  assert (Happ : forall l1 l2, gap_weight nZ (l1 ++ l2) = gap_weight nZ l1 + gap_weight nZ l2).
  { induction l1 as [|[b0 s0] l1 IH]; intros l2; cbn [app gap_weight]; [lia| rewrite IH; lia]. }
  set (F' := Z.max FLOOR2 LMm.task_unmapped_base).
  assert (HF'v : F' = LMm.task_unmapped_base) by (unfold F', LMm.task_unmapped_base, FLOOR2; lia).
  assert (HF'al : F' mod page_size = 0) by (rewrite HF'v; unfold LMm.task_unmapped_base, page_size; reflexivity).
  assert (HW' : F' + nZ + gap_weight nZ (List.filter (live_at F') (vm_maps h ++ V)) <= alloc_top h).
  { rewrite List.filter_app, Happ.
    pose proof (gap_weight_filter_mono2 nZ FLOOR2 F' (vm_maps h) ltac:(lia)
                  ltac:(rewrite HF'v; unfold LMm.task_unmapped_base, FLOOR2; lia)) as M1.
    fold Lf in M1. rewrite (gap_weight_sizes nZ Lf) in M1. fold N LV in M1. rewrite Z.mul_add_distr_l in M1.
    pose proof (gap_weight_filter_le nZ (live_at F') V ltac:(lia)) as M2.
    rewrite Htop. assert (HF'n : F' = 183251939328) by (rewrite HF'v; reflexivity).
    assert (HNn : 0 <= N) by (unfold N; lia).
    unfold PGSZ, RMAX2, KLIM2, FLOOR2, SMALL2, NMAX2 in *.
    destruct Hreq as [Hs|[Hc Hb]].
    - assert (HN : N <= 2^21) by lia.
      assert (HP : N * nZ <= 2^21 * 2^25) by (apply Z.mul_le_mono_nonneg; lia).
      lia.
    - assert (HP : N * nZ <= 15999 * 2^33) by (apply Z.mul_le_mono_nonneg; lia).
      lia. }
  assert (Hinv : scan_inv (vm_maps h ++ V) nZ F' (alloc_top h) F').
  { split; [exact HF'al|]. split; [lia| exact HW']. }
  assert (EX : exists g, gap_at (vm_maps h ++ V) nZ F' (alloc_top h) g).
  { eapply scan with (k := length (List.filter (live_at F') (vm_maps h ++ V))) (c := F');
      first [exact Hinv | apply le_n | lia | (rewrite HF'v; unfold LMm.task_unmapped_base; lia) | (rewrite Htop; lia)]. }
  destruct EX as (g & Hgal & HgF & Hgtop & Hgfree).
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). fold h in S1, S2, S3, S4.
  rewrite region_free_app_iff in Hgfree. apply andb_prop in Hgfree as [Hgm HgVf].
  assert (Hrf : region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true).
  { rewrite region_free_app_iff, Hgm, Bool.andb_true_r.
    apply region_free_intro. intros a sz Hin.
    destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
    - fold h in Hr. unfold ehi in Hr. cbn [fst snd] in Hr.
      rewrite HF'v in HgF. unfold LMm.task_unmapped_base in HgF.
      unfold iv_overlap. rewrite u64_lit' by (rewrite Htop in Hgtop; lia).
      apply andb_false_iff. left. apply Z.ltb_ge. lia.
    - exact (region_free_In_ov _ _ _ _ _ HgVf HV). }
  intros thp hint. apply LPl.linux_place_exists; [lia| exact HnAl|].
  exists g. right. split; [exact Hgal|]. split; [rewrite HF'v in HgF; exact HgF|]. split; [exact Hgtop| exact Hrf].
Qed.

Lemma gk2_budget : forall mo nZ,
  vm_clean mo -> LIM2 <= vm_limit (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  (nZ <= SMALLREQ \/ vm_live_bytes (m_vmmaps mo) + nZ <= KLIM2) ->
  vm_backing_used mo + nZ <= vm_limit (m_vmmaps mo).
Proof.
  intros mo nZ Hc HL2 Hl Hreq. pose proof (vm_backing_used_le_live mo Hc).
  unfold LIM2, KLIM2, SMALLREQ in *. lia.
Qed.

(* The two premises Unforced.mmap_anon_grant takes: Linux's placement for the run's thp and the NULL hint,
   and for rw the backing. *)
Lemma gk2_refusable_false : forall {CE : Ceiling} L pbrk mo len prot,
  KL L pbrk mo -> GK (m_vmmaps mo) -> LIM2 <= vm_limit (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < len -> prot = PROT_NONE \/ prot = PROT_RW ->
  (mmap_len len <= SMALLREQ \/ vm_live_bytes (m_vmmaps mo) + mmap_len len <= KLIM2) ->
  (mmap_len len <= SMALL2 \/ (kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 /\ mmap_len len <= RMAX2)) ->
  (exists a0, LMm.linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) a0)
  /\ (prot = PROT_RW -> mmap_noreserve_backed_ok (Z_to_bv 64 MAPF) mo (mmap_len len) = true).
Proof.
  intros CE L pbrk mo len prot HK HG HL2 Hl Hlen Hprot Hreq Hgap.
  pose proof (mmap_len_ge len Hlen) as Hb. pose proof (mmap_len_aligned len) as Hal.
  split.
  - exact (gk2_gap L pbrk mo (mmap_len len) HK HG Hl ltac:(lia) ltac:(rewrite page_size_eq; exact Hal) Hgap _ _).
  - intros _. unfold mmap_noreserve_backed_ok. change (mmap_noreserve_b (Z_to_bv 64 MAPF)) with false. cbn iota.
    rewrite (proj2 (Z.leb_le _ _)); [reflexivity|].
    apply gk2_budget; [exact (minv_clean _ (kl_minv _ _ _ HK))| exact HL2| exact Hl| exact Hreq].
Qed.

Lemma gk2_mmap_noerr : forall {CE : Ceiling} L pbrk mo len prot rsp mo' evs,
  KL L pbrk mo -> GK (m_vmmaps mo) -> LIM2 <= vm_limit (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < len < 2^63 -> prot = PROT_NONE \/ prot = PROT_RW ->
  (mmap_len len <= SMALLREQ \/ vm_live_bytes (m_vmmaps mo) + mmap_len len <= KLIM2) ->
  (mmap_len len <= SMALL2 \/ (kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 /\ mmap_len len <= RMAX2)) ->
  nstep (NMmap 0 len prot MAPF) mo rsp mo' evs -> errno_of (eff_ret rsp) = None.
Proof.
  intros CE L pbrk mo len prot rsp mo' evs HK HG HL2 Hl Hlen Hprot Hreq Hgap Hst.
  pose proof (mmap_len_ge len ltac:(lia)) as Hb.
  destruct (gk2_refusable_false L pbrk mo len prot HK HG HL2 Hl ltac:(lia) Hprot Hreq Hgap) as [Hpl Hbk].
  exact (nstep_mmap_anon_noerr len prot mo rsp mo' evs ltac:(lia) ltac:(lia) Hprot Hpl Hbk Hst).
Qed.

Lemma gk2_mprotect_budget : forall mo a n,
  vm_clean mo -> LIM2 <= vm_limit (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  mprotect_budget_ok mo a n = true.
Proof.
  intros mo a n Hc HL2 Hl. unfold mprotect_budget_ok, vm_backing_within_limit.
  apply Z.leb_le.
  pose proof (vm_backing_used_le_live (mprotect_model_next mo a n) (vm_clean_mprotect_model_next mo a n Hc)) as H.
  assert (E : vm_live_bytes (m_vmmaps (mprotect_model_next mo a n)) = vm_live_bytes (m_vmmaps mo)) by reflexivity.
  assert (E2 : vm_limit (m_vmmaps (mprotect_model_next mo a n)) = vm_limit (m_vmmaps mo)) by reflexivity.
  rewrite E2. unfold LIM2, KLIM2, SMALLREQ in *. lia.
Qed.
