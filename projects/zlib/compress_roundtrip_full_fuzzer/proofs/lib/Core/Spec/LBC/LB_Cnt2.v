(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Cnt2 — the ledger count at a call boundary (pc-inflate,           ;           s1). NEW.

    At every QI boundary (INVL x0, SINV x0, AQ P) the ledger's groups are the RKGroup regions (ir_groups), each of
    which hosts its own group at offset 0 (ig_top), so there are at most ngroups <= NG P of them (live ngroups_le).
    Its metas are the RKMeta regions (ir_metas), whose lengths 2^j pages are pairwise distinct with
    1 <= j <= meta_alloc_shift (qm_dist, qm_len), and the shift is at most 9 once NCAP P <= 32000 (qm_shift,
    aq_carved). So [lcnt_le_NG]: lcnt L <= NG P + 9. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.STree
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.KInv ubsan_halts.Spec.MI_Inv ubsan_halts.Spec.MI_Cnt Core.Spec.LB_Tables
  Core.Spec.LB_Inv Core.Spec.LB_Cnt Core.Spec.LB_WSlot.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma nodup_map_on {A B} (f : A -> B) (l : list A) : List.NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> List.NoDup (map f l).
Proof.
  induction l as [|a l IH]; intros ND Hinj; cbn; [constructor|].
  inversion ND as [|? ? NI ND']; subst. constructor.
  - intros Hin. apply in_map_iff in Hin as (y & Ey & Hy).
    assert (a = y) by (apply Hinj; [left; reflexivity| right; exact Hy| symmetry; exact Ey]). subst. contradiction.
  - apply IH; [exact ND'|]. intros x y Hx Hy E. apply Hinj; [right; exact Hx| right; exact Hy| exact E].
Qed.

Lemma length_filter_le' {A} (f : A -> bool) (l : list A) : (length (List.filter f l) <= length l)%nat.
Proof. induction l as [|a l IH]; cbn; [lia|]. destruct (f a); cbn; lia. Qed.

Lemma map_to_list_same {V} (m : gmap N V) i x y :
  In (i, x) (map_to_list m) -> In (i, y) (map_to_list m) -> x = y.
Proof.
  intros H1 H2. apply list_elem_of_In in H1. apply list_elem_of_In in H2.
  apply elem_of_map_to_list in H1. apply elem_of_map_to_list in H2. rewrite H1 in H2. injection H2 as ->. reflexivity.
Qed.

Lemma group_count_le X st L BL LS : INVL X st L BL LS -> x_orph X = None ->
  Z.of_nat (length (ld_groups L)) <= ngroups st.
Proof.
  intros INV HX. destruct INV as (IR & _ & _ & _ & IG & _ & _).
  pose proof (ir_groups _ _ _ IR) as Hgr.
  destruct IG as [_ _ _ Htop _].
  rewrite (Permutation_length Hgr), length_map.
  set (GR := List.filter (fun kr : N * region => match r_kind (snd kr) with RKGroup => true | _ => false end)
                         (map_to_list (s_regions st))).
  unfold ngroups, zlen.
  assert (ND : List.NoDup (map (fun kr : N * region => (fst kr, 0%Z)) GR)).
  { apply nodup_map_on.
    - apply List.NoDup_filter. apply NoDup_ListNoDup. apply NoDup_map_to_list.
    - intros [i1 r1] [i2 r2] H1 H2 E. cbn in E. injection E as E. subst i2.
      apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
      rewrite (map_to_list_same _ _ _ _ H1 H2). reflexivity. }
  assert (INC : incl (map (fun kr : N * region => (fst kr, 0%Z)) GR) (map snd (gmetas st))).
  { intros b Hb. apply in_map_iff in Hb as ([rid r] & <- & Hin). cbn [fst].
    apply filter_In in Hin as [Hin Hk]. cbn [snd] in Hk.
    apply list_elem_of_In in Hin. apply elem_of_map_to_list in Hin.
    assert (HK : r_kind r = RKGroup) by (revert Hk; destruct (r_kind r); intros Hk; first [reflexivity | discriminate Hk]).
    destruct (Htop rid r Hin HK ltac:(rewrite HX; discriminate)) as (m & (ai & Hg) & _).
    apply in_map_iff. exists (m, (rid, 0%Z)). split; [reflexivity|].
    unfold gmetas, groups_l. apply in_flat_map. exists ((rid, 0%Z), mkGhdr (Some m) ai). split.
    - apply list_elem_of_In. apply elem_of_map_to_list. exact Hg.
    - cbn. left. reflexivity. }
  pose proof (List.NoDup_incl_length ND INC) as LE. rewrite !length_map in LE. lia.
Qed.

Lemma meta_count_le X st L BL LS P : INVL X st L BL LS -> SINV X st BL -> AQ st BL P -> NCAP P <= 32000 ->
  Z.of_nat (length (ld_metas L)) <= 9.
Proof.
  intros INV SI HAQ HN. destruct INV as (IR & _).
  pose proof (ir_metas _ _ _ IR) as Hmt. pose proof (proj1 (ir_shift _ _ _ IR)) as S0.
  rewrite (Permutation_length Hmt), length_map.
  set (MRg := List.filter (fun kr : N * region => match r_kind (snd kr) with RKMeta => true | _ => false end)
                          (map_to_list (s_regions st))).
  set (s := c_meta_alloc_shift (s_ctx st)) in *.
  pose proof (qm_len _ _ _ SI) as QL. pose proof (qm_dist _ _ _ SI) as QD. pose proof (qm_shift _ _ _ SI) as QS.
  pose proof (aq_carved _ _ _ HAQ) as AC. fold s in QL, QS.
  assert (NC0 : 0 <= ncarved st) by (unfold ncarved, zlen; lia).
  assert (S9 : s <= 9).
  { destruct (Z.le_gt_cases s 9) as [|Hs]; [assumption|]. exfalso.
    specialize (QS ltac:(lia)).
    assert (2^10 <= 2^s) by (apply Z.pow_le_mono_r; lia). lia. }
  assert (KM : forall kr, In kr MRg -> s_regions st !! fst kr = Some (snd kr) /\ r_kind (snd kr) = RKMeta).
  { intros [rid r] Hin. apply filter_In in Hin as [Hin Hk]. cbn [fst snd] in *.
    apply list_elem_of_In in Hin. apply elem_of_map_to_list in Hin. split; [exact Hin|].
    revert Hk; destruct (r_kind r); intros Hk; first [reflexivity | discriminate Hk]. }
  assert (ND : List.NoDup (map (fun kr : N * region => r_len (snd kr)) MRg)).
  { apply nodup_map_on.
    - apply List.NoDup_filter. apply NoDup_ListNoDup. apply NoDup_map_to_list.
    - intros [i1 r1] [i2 r2] H1 H2 E. cbn in E.
      destruct (KM _ H1) as [L1 K1]. destruct (KM _ H2) as [L2 K2]. cbn [fst snd] in *.
      destruct (N.eq_dec i1 i2) as [<-|NE].
      + rewrite L1 in L2. injection L2 as ->. reflexivity.
      + exfalso. exact (QD i1 i2 r1 r2 L1 L2 K1 K2 NE E). }
  assert (INC : incl (map (fun kr : N * region => r_len (snd kr)) MRg) (map (fun j => 2 ^ j * PGSZ) (zrange 1 s))).
  { intros x Hx. apply in_map_iff in Hx as ([rid r] & <- & Hin). destruct (KM _ Hin) as [Lr Kr]. cbn [fst snd] in *.
    destruct (QL rid r Lr Kr) as (j & Hj & Ej). rewrite Ej.
    apply in_map_iff. exists j. split; [reflexivity|]. apply in_zrange; lia. }
  pose proof (List.NoDup_incl_length ND INC) as LE. unfold zrange in LE. rewrite !length_map, length_seq in LE.
  lia.
Qed.

Lemma lcnt_le_len L : lcnt L <= Z.of_nat (length (ld_groups L)) + Z.of_nat (length (ld_metas L)).
Proof.
  unfold lcnt. pose proof (length_filter_le' gabove (ld_groups L)). pose proof (length_filter_le' mabove (ld_metas L)). lia.
Qed.

Theorem lcnt_le_NG st L BL LS P : INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> NG P + 200 <= NMAX2 ->
  lcnt L <= NG P + 9.
Proof.
  intros INV SI HAQ HNG.
  destruct (SINV_QPOST P [] BL st x0 eq_refl SI HAQ) as (SGst & _ & Ast).
  pose proof (ngroups_le x0 st L BL LS P INV SGst Ast) as NGl.
  pose proof (group_count_le x0 st L BL LS INV eq_refl) as GC.
  pose proof (meta_count_le x0 st L BL LS P INV SI HAQ ltac:(unfold NCAP, NMAX2 in *; lia)) as MC.
  pose proof (lcnt_le_len L). lia.
Qed.
