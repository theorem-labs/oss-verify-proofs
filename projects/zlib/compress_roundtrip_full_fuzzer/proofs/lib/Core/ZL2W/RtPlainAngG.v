(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlainAngG (unit-d,           ;           s1). NEW.
    The free gap the angelic plain law's fresh maps are placed in:       's                           , its proof
    copied word for word up to the scan's result, which it then packs into [vm_gap_available]. Here the scan's gap
    is returned AS IS, with its floor: page-aligned, at or above FLOOR2 = 2^35, ending at or below alloc_top, and
    free of every reserved range and map. (Unforced2 is unedited.) *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.LBC.LB_MapCap.
Import ListNotations.
Open Scope Z_scope.


Lemma gap_floor2 : forall {CE : Ceiling} L pbrk mo nZ,
  KL L pbrk mo -> GK (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < nZ -> nZ mod page_size = 0 ->
  (nZ <= SMALL2 \/ (kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 /\ nZ <= RMAX2)) ->
  exists g, g mod page_size = 0 /\ FLOOR2 <= g /\ g + nZ <= alloc_top (m_vmmaps mo)
            /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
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
  (*         (        G3,           ), lps 7706: the reserved ledger now also holds the vDSO pair at the top of the
     window (KInv.kl_resv_top's second case), so the gap is searched clear of vm_maps AND the pair, in the window
     [max FLOOR2 task_unmapped_base, alloc_top), as Spec/LBC/Unforced2.gk2_gap's 7706 port does; the window's floor
     is at least FLOOR2, so the statement is kept. *)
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
  rewrite region_free_app_iff in Hgfree. apply andb_prop in Hgfree as [Hgm HgVf].
  exists g. split; [exact Hgal|].
  split; [rewrite HF'v in HgF; unfold LMm.task_unmapped_base in HgF; unfold FLOOR2; lia|].
  split; [exact Hgtop|].
  rewrite region_free_app_iff, Hgm, Bool.andb_true_r.
  apply region_free_intro. intros a sz Hin.
  destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
  - fold h in Hr. unfold ehi in Hr. cbn [fst snd] in Hr.
    rewrite HF'v in HgF. unfold LMm.task_unmapped_base in HgF.
    unfold iv_overlap. rewrite u64_lit' by (rewrite Htop in Hgtop; lia).
    apply andb_false_iff. left. apply Z.ltb_ge. lia.
  - exact (region_free_In_ov _ _ _ _ _ HgVf HV).
Qed.

(*          (          R6,           ), lps 7706: the same gap for a request up to one PMD larger than gap_floor2's
   bounds. Linux's THP path (Sys/Mm/Mmap.linux_place) first searches for [nZ + pmd_size] bytes; this is the fit
   that search finds at or above FLOOR2. The proof is gap_floor2's, with the weight bound for the larger size. *)
Lemma gap_floor2_pmd : forall {CE : Ceiling} L pbrk mo nZ,
  KL L pbrk mo -> GK (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < nZ -> nZ mod page_size = 0 ->
  (nZ <= SMALL2 + LMm.pmd_size \/ (kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 /\ nZ <= RMAX2 + LMm.pmd_size)) ->
  exists g, g mod page_size = 0 /\ FLOOR2 <= g /\ g + nZ <= alloc_top (m_vmmaps mo)
            /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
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
    unfold PGSZ, RMAX2, KLIM2, FLOOR2, SMALL2, NMAX2, LMm.pmd_size in *.
    destruct Hreq as [Hs|[Hc Hb]].
    - assert (HN : N <= 2^21) by lia.
      assert (HP : N * nZ <= 2^21 * (2^25 + 2097152)) by (apply Z.mul_le_mono_nonneg; lia).
      lia.
    - assert (HP : N * nZ <= 15999 * (2^33 + 2097152)) by (apply Z.mul_le_mono_nonneg; lia).
      lia. }
  assert (Hinv : scan_inv (vm_maps h ++ V) nZ F' (alloc_top h) F').
  { split; [exact HF'al|]. split; [lia| exact HW']. }
  assert (EX : exists g, gap_at (vm_maps h ++ V) nZ F' (alloc_top h) g).
  { eapply scan with (k := length (List.filter (live_at F') (vm_maps h ++ V))) (c := F');
      first [exact Hinv | apply le_n | lia | (rewrite HF'v; unfold LMm.task_unmapped_base; lia) | (rewrite Htop; lia)]. }
  destruct EX as (g & Hgal & HgF & Hgtop & Hgfree).
  rewrite region_free_app_iff in Hgfree. apply andb_prop in Hgfree as [Hgm HgVf].
  exists g. split; [exact Hgal|].
  split; [rewrite HF'v in HgF; unfold LMm.task_unmapped_base in HgF; unfold FLOOR2; lia|].
  split; [exact Hgtop|].
  rewrite region_free_app_iff, Hgm, Bool.andb_true_r.
  apply region_free_intro. intros a sz Hin.
  destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
  - fold h in Hr. unfold ehi in Hr. cbn [fst snd] in Hr.
    rewrite HF'v in HgF. unfold LMm.task_unmapped_base in HgF.
    unfold iv_overlap. rewrite u64_lit' by (rewrite Htop in Hgtop; lia).
    apply andb_false_iff. left. apply Z.ltb_ge. lia.
  - exact (region_free_In_ov _ _ _ _ _ HgVf HV).
Qed.

(*          (          R6-iv,           ), lps 7706: gap_floor2 below a search top T anywhere in
   [page_round_down mmap_base_min, alloc_top] (R6': lps's search top mmap_top = min mb (page_round_down alloc_top)
   lies there once mmap_base_min <= mb), COUNT branch only, with the angelic side's request cap
   Spec/LBC/LB_MapCap.RCAP3. The proof is gap_floor2's, with the weight bound at the lower top. *)
Lemma gap_floor2_top : forall {CE : Ceiling} L pbrk mo nZ T,
  KL L pbrk mo -> GK (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < nZ -> nZ mod page_size = 0 ->
  page_round_down_Z mmap_base_min <= T -> T <= alloc_top (m_vmmaps mo) ->
  kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 -> nZ <= LB_MapCap.RCAP3 ->
  exists g, g mod page_size = 0 /\ FLOOR2 <= g /\ g + nZ <= T
            /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
Proof.
  intros CE L pbrk mo nZ T HK (G1 & G2 & G3) Hlive HnZ HnAl HT0 HT1 Hc Hb.
  unfold kcnt in Hc.
  set (h := m_vmmaps mo) in *.
  pose proof (kl_top _ _ _ HK) as Htop. fold h in Htop.
  rewrite Htop in HT1.
  assert (HT0' : page_round_down_Z mmap_base_min = mmap_base_min) by (vm_compute; reflexivity).
  rewrite HT0' in HT0. unfold mmap_base_min in HT0.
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
  assert (HgV : gap_weight nZ V <= 20 * 4096 + 2 * (nZ + 4096)).
  { unfold V, vdso_reserved. destruct (_ <? page_size)%Z; cbn [gap_weight]; [lia|].
    pose proof (vdso_text_pages_pos (m_kernel mo)). pose proof (vdso_text_pages_le (m_kernel mo)).
    unfold vdso_vvar_pages, page_size in *. rewrite !u64_lit' by lia. lia. }
  assert (Happ : forall l1 l2, gap_weight nZ (l1 ++ l2) = gap_weight nZ l1 + gap_weight nZ l2).
  { induction l1 as [|[b0 s0] l1 IH]; intros l2; cbn [app gap_weight]; [lia| rewrite IH; lia]. }
  set (F' := Z.max FLOOR2 LMm.task_unmapped_base).
  assert (HF'v : F' = LMm.task_unmapped_base) by (unfold F', LMm.task_unmapped_base, FLOOR2; lia).
  assert (HF'al : F' mod page_size = 0) by (rewrite HF'v; unfold LMm.task_unmapped_base, page_size; reflexivity).
  assert (HW' : F' + nZ + gap_weight nZ (List.filter (live_at F') (vm_maps h ++ V)) <= T).
  { rewrite List.filter_app, Happ.
    pose proof (gap_weight_filter_mono2 nZ FLOOR2 F' (vm_maps h) ltac:(lia)
                  ltac:(rewrite HF'v; unfold LMm.task_unmapped_base, FLOOR2; lia)) as M1.
    fold Lf in M1. rewrite (gap_weight_sizes nZ Lf) in M1. fold N LV in M1. rewrite Z.mul_add_distr_l in M1.
    pose proof (gap_weight_filter_le nZ (live_at F') V ltac:(lia)) as M2.
    pose proof HF'v as HF'n. unfold LMm.task_unmapped_base in HF'n.
    assert (HNn : 0 <= N) by (unfold N; lia).
    assert (HP : N * nZ <= (NMAX2 - 1) * LB_MapCap.RCAP3) by (apply Z.mul_le_mono_nonneg; lia).
    unfold PGSZ, KLIM2, FLOOR2, NMAX2, LB_MapCap.RCAP3 in *.
    lia. }
  assert (Hinv : scan_inv (vm_maps h ++ V) nZ F' T F').
  { split; [exact HF'al|]. split; [lia| exact HW']. }
  assert (EX : exists g, gap_at (vm_maps h ++ V) nZ F' T g).
  { eapply scan with (k := length (List.filter (live_at F') (vm_maps h ++ V))) (c := F');
      first [exact Hinv | apply le_n | lia | (rewrite HF'v; unfold LMm.task_unmapped_base; lia)]. }
  destruct EX as (g & Hgal & HgF & Hgtop & Hgfree).
  rewrite region_free_app_iff in Hgfree. apply andb_prop in Hgfree as [Hgm HgVf].
  exists g. split; [exact Hgal|].
  split; [rewrite HF'v in HgF; unfold LMm.task_unmapped_base in HgF; unfold FLOOR2; lia|].
  split; [exact Hgtop|].
  rewrite region_free_app_iff, Hgm, Bool.andb_true_r.
  apply region_free_intro. intros a sz Hin.
  destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
  - fold h in Hr. unfold ehi in Hr. cbn [fst snd] in Hr.
    rewrite HF'v in HgF. unfold LMm.task_unmapped_base in HgF.
    unfold iv_overlap. rewrite u64_lit' by lia.
    apply andb_false_iff. left. apply Z.ltb_ge. lia.
  - exact (region_free_In_ov _ _ _ _ _ HgVf HV).
Qed.

(*           the same at the THP size (gap_floor2_pmd's form): a request up to one PMD above the cap *)
Lemma gap_floor2_top_pmd : forall {CE : Ceiling} L pbrk mo nZ T,
  KL L pbrk mo -> GK (m_vmmaps mo) -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  0 < nZ -> nZ mod page_size = 0 ->
  page_round_down_Z mmap_base_min <= T -> T <= alloc_top (m_vmmaps mo) ->
  kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 -> nZ <= LB_MapCap.RCAP3 + LMm.pmd_size ->
  exists g, g mod page_size = 0 /\ FLOOR2 <= g /\ g + nZ <= T
            /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
Proof.
  intros CE L pbrk mo nZ T HK (G1 & G2 & G3) Hlive HnZ HnAl HT0 HT1 Hc Hb.
  unfold kcnt in Hc.
  set (h := m_vmmaps mo) in *.
  pose proof (kl_top _ _ _ HK) as Htop. fold h in Htop.
  rewrite Htop in HT1.
  assert (HT0' : page_round_down_Z mmap_base_min = mmap_base_min) by (vm_compute; reflexivity).
  rewrite HT0' in HT0. unfold mmap_base_min in HT0.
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
  assert (HgV : gap_weight nZ V <= 20 * 4096 + 2 * (nZ + 4096)).
  { unfold V, vdso_reserved. destruct (_ <? page_size)%Z; cbn [gap_weight]; [lia|].
    pose proof (vdso_text_pages_pos (m_kernel mo)). pose proof (vdso_text_pages_le (m_kernel mo)).
    unfold vdso_vvar_pages, page_size in *. rewrite !u64_lit' by lia. lia. }
  assert (Happ : forall l1 l2, gap_weight nZ (l1 ++ l2) = gap_weight nZ l1 + gap_weight nZ l2).
  { induction l1 as [|[b0 s0] l1 IH]; intros l2; cbn [app gap_weight]; [lia| rewrite IH; lia]. }
  set (F' := Z.max FLOOR2 LMm.task_unmapped_base).
  assert (HF'v : F' = LMm.task_unmapped_base) by (unfold F', LMm.task_unmapped_base, FLOOR2; lia).
  assert (HF'al : F' mod page_size = 0) by (rewrite HF'v; unfold LMm.task_unmapped_base, page_size; reflexivity).
  assert (HW' : F' + nZ + gap_weight nZ (List.filter (live_at F') (vm_maps h ++ V)) <= T).
  { rewrite List.filter_app, Happ.
    pose proof (gap_weight_filter_mono2 nZ FLOOR2 F' (vm_maps h) ltac:(lia)
                  ltac:(rewrite HF'v; unfold LMm.task_unmapped_base, FLOOR2; lia)) as M1.
    fold Lf in M1. rewrite (gap_weight_sizes nZ Lf) in M1. fold N LV in M1. rewrite Z.mul_add_distr_l in M1.
    pose proof (gap_weight_filter_le nZ (live_at F') V ltac:(lia)) as M2.
    pose proof HF'v as HF'n. unfold LMm.task_unmapped_base in HF'n.
    assert (HNn : 0 <= N) by (unfold N; lia).
    assert (HP : N * nZ <= (NMAX2 - 1) * (LB_MapCap.RCAP3 + LMm.pmd_size)) by (apply Z.mul_le_mono_nonneg; lia).
    unfold PGSZ, KLIM2, FLOOR2, NMAX2, LB_MapCap.RCAP3, LMm.pmd_size in *.
    lia. }
  assert (Hinv : scan_inv (vm_maps h ++ V) nZ F' T F').
  { split; [exact HF'al|]. split; [lia| exact HW']. }
  assert (EX : exists g, gap_at (vm_maps h ++ V) nZ F' T g).
  { eapply scan with (k := length (List.filter (live_at F') (vm_maps h ++ V))) (c := F');
      first [exact Hinv | apply le_n | lia | (rewrite HF'v; unfold LMm.task_unmapped_base; lia)]. }
  destruct EX as (g & Hgal & HgF & Hgtop & Hgfree).
  rewrite region_free_app_iff in Hgfree. apply andb_prop in Hgfree as [Hgm HgVf].
  exists g. split; [exact Hgal|].
  split; [rewrite HF'v in HgF; unfold LMm.task_unmapped_base in HgF; unfold FLOOR2; lia|].
  split; [exact Hgtop|].
  rewrite region_free_app_iff, Hgm, Bool.andb_true_r.
  apply region_free_intro. intros a sz Hin.
  destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
  - fold h in Hr. unfold ehi in Hr. cbn [fst snd] in Hr.
    rewrite HF'v in HgF. unfold LMm.task_unmapped_base in HgF.
    unfold iv_overlap. rewrite u64_lit' by lia.
    apply andb_false_iff. left. apply Z.ltb_ge. lia.
  - exact (region_free_In_ov _ _ _ _ _ HgVf HV).
Qed.
