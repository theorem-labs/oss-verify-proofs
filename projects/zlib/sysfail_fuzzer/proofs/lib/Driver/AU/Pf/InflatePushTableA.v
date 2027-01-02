(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ZtLawsPfA ZtSyncPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP A_minvA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr.

Definition separate la := forall a, LibBlkMapA.in_ablk3 (A_minvA.lib_arenaA la) a -> ~LibRepA.ihdr_rangeA a.
Lemma separate_from_heap {rc:runConstT}
    (AI:@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface rc) L R st F la lbl m :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L R st (A_minvA.LBa F la lbl) m ->
  separate la.
Proof.
  intros heap a (b & member & within) inside.
  pose proof (A_minvA.In_lib_arenaA b la member) as listed.
  assert (full:In b (ArmStmtSAU.ac_lb F ++ la ++ lbl)) by (apply in_or_app;right;apply in_or_app;now left).
  destruct (A_minvA.blkA_range AI L R st F la lbl m b heap full) as (block & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block)) as low.
  change (ab3_addr b<=a<ab3_addr b+ArmStmtSAU.ab3_size b) in within.
  assert (AddrAUS.d_ihdr+48<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
    by (apply Z.leb_le;reflexivity).
  unfold LibRepA.ihdr_rangeA in inside. lia.
Qed.

Definition put_syncA t id g :=
  let updated := DslZlibS.zt_set_heads t (DslZlib.hd_update (DslZlibS.zt_heads t) id g) in
  DslZlibS.zt_set_ibufs updated (DslZlib.ib_update (DslZlibS.zt_ibufs updated) id
    (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlibS.zt_ibufs updated) id) g)).

Definition TREP_HEAD_PUT_SYNC_A := forall m mx t la ha id g,
  trepA m t la ha -> separate la -> In id (map fst (DslZlibS.zt_heads t)) ->
  (DslZlibS.zt_ihdr t=id -> In id (map fst (DslZlibS.zt_ibufs t))) ->
  ZtSyncA.bufs_keptA (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g ->
  head_repA mx la ha (id,g) ->
  LibRepA.keepsA m mx (fun a=>tfpA t la ha a /\
    forall r, In r (head_rangesA ha (id,g)) -> ~(fst r<=a<fst r+snd r)) ->
  trepA mx (put_syncA t id g) la ha.

  Lemma win_bytesA_proj : forall t t', DslZlibS.zt_win t' = DslZlibS.zt_win t -> win_bytesA t' = win_bytesA t.
  Proof. intros t t' E. unfold win_bytesA. rewrite E. reflexivity. Qed.
  Lemma win_repA_proj : forall m t t' LA, DslZlibS.zt_win t' = DslZlibS.zt_win t -> win_repA m t LA -> win_repA m t' LA.
  Proof. intros m t t' LA E W. unfold win_repA in *. rewrite (win_bytesA_proj t t' E). exact W. Qed.
  Lemma win_repA_frame : forall m m' t LA b, win_repA m t LA -> sc_win_blkA LA = Some b ->
    (forall x, 0 <= x < 2^64 -> ab3_addr b + 16 <= x < ab3_addr b + 16 + Z.of_N DslZlib.SC_WIN -> m' (Mem.wa x) = m (Mem.wa x)) ->
    win_repA m' t LA.
  Proof.
    intros m m' t LA b (L4 & b' & Eb & Sz & RW) E AG. rewrite E in Eb. injection Eb as <-.
    split; [exact L4|]. exists b. split; [exact E|]. split; [exact Sz|].
    eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx. rewrite zbytesA_size, win_bytesA_length, zof_ntonatA in Hx.
    apply AG; [exact Hx0| lia].
  Qed.
  Lemma ihdr_cellsA_keep : forall (m m' : mem) h e n c emax nmax cmax pad,
    rw_cells psegsAUS m AddrAUS.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad] ->
    (forall x, 0 <= x < 2^64 -> LibRepA.ihdr_rangeA x -> m' (Mem.wa x) = m (Mem.wa x)) ->
    rw_cells psegsAUS m' AddrAUS.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad].
  Proof.
    intros m m' h e n c emax nmax cmax pad RW AG. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
    apply AG; [exact Hx0| unfold LibRepA.ihdr_rangeA; lia].
  Qed.

  Lemma heads_posA : forall m LA HA heads i, Forall (head_repA m LA HA) heads -> In i (map fst heads) -> 0 < i.
  Proof.
    intros m LA HA heads i HR Hi. apply in_map_iff in Hi. destruct Hi as ([i' g] & E & He). cbn in E. subst i'.
    exact (proj1 (proj1 (Forall_forall _ _) HR (i, g) He)).
  Qed.
Lemma flat_views_otherSA : forall HA t t' id g' l, DslZlibS.zt_heads t' = DslZlib.hd_update (DslZlibS.zt_heads t) id g' ->
  ~ In id (map fst l) -> flat_map (view_rangesA HA t') l = flat_map (view_rangesA HA t) l.
Proof.
  intros HA t t' id g' l E NI. induction l as [|[i b] r IH]; cbn [flat_map]; [reflexivity|].
  cbn in NI. assert (NE : i <> id) by (intros ->; apply NI; left; reflexivity).
  rewrite IH by (intros H; apply NI; right; exact H). f_equal.
  unfold view_rangesA. rewrite E, hd_lookup_update_otherA by exact NE. reflexivity.
Qed.

Lemma trep_rangesA_put_syncA : forall m t LA HA id g', trepA m t LA HA -> In id (map fst (DslZlibS.zt_heads t)) ->
  ZtSyncA.bufs_keptA (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
  (In id (map fst (DslZlibS.zt_ibufs t)) ->
     Permutation (trep_rangesA t LA HA) (trep_rangesA (put_syncA t id g') LA HA))
  /\ (~ In id (map fst (DslZlibS.zt_ibufs t)) ->
     sublA (trep_rangesA (put_syncA t id g') LA HA) (trep_rangesA t LA HA)).
Proof.
  intros m t LA HA id g' (_ & _ & _ & _ & _ & _ & IB & _ & NDV) Hid BK.
  set (b0 := DslZlib.ib_lookup (DslZlibS.zt_ibufs t) id) in *.
  set (b' := DslZlib.ib_sync b0 g') in *.
  set (t' := put_syncA t id g').
  assert (EHt : DslZlibS.zt_heads t' = DslZlib.hd_update (DslZlibS.zt_heads t) id g') by reflexivity.
  assert (EBt : DslZlibS.zt_ibufs t' = DslZlib.ib_update (DslZlibS.zt_ibufs t) id b') by reflexivity.
  destruct (hd_splitA (DslZlibS.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof BK as BK0. rewrite EL in BK0. destruct BK0 as (KE & KN & KC & M1 & M2 & M3).
  assert (HLS : DslZlib.hd_lookup (DslZlibS.zt_heads t') id = g') by (rewrite EHt; apply hd_lookup_update_sameA).
  set (S := match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end).
  assert (HSE : head_rangesA HA (id, g') = S ++ obuf_rangeA HA (hkeyA id 1) (gzh_extra g') ++ obuf_rangeA HA (hkeyA id 2) (gzh_name g')
                                          ++ obuf_rangeA HA (hkeyA id 3) (gzh_comment g')) by reflexivity.
  assert (HID : head_rangesA HA (id, g0) = S ++ obuf_rangeA HA (hkeyA id 1) (gzh_extra g0) ++ obuf_rangeA HA (hkeyA id 2) (gzh_name g0)
                                          ++ obuf_rangeA HA (hkeyA id 3) (gzh_comment g0)) by reflexivity.
  split.
  - intros Hv.
    assert (IB0 : (forall l, gzh_extra g0 = Some l -> DslZlib.ib_extra b0 = Some l)
                  /\ (forall l, gzh_name g0 = Some l -> DslZlib.ib_name b0 = Some l)
                  /\ (forall l, gzh_comment g0 = Some l -> DslZlib.ib_comm b0 = Some l)).
    { pose proof (IB id b0 (ib_lookup_inSA _ _ Hv)) as X. cbv zeta in X. rewrite EL in X. exact X. }
    destruct (ib_splitSA (DslZlibS.zt_ibufs t) id b' Hv) as (ipre & b0' & ipost & EI & NIp & LI & UI).
    assert (Eb0 : b0' = b0) by (unfold b0; rewrite LI; reflexivity). rewrite Eb0 in EI.
    assert (NIq : ~ In id (map fst ipost)).
    { pose proof NDV as N. rewrite EI, map_app in N. apply NoDup_ListNoDup in N. apply List.NoDup_app_remove_l in N.
      cbn in N. apply List.NoDup_cons_iff in N. exact (proj1 N). }
    assert (VID : view_rangesA HA t (id, b0) = obuf_rangeA HA (hkeyA id 1) (clearedA (gzh_extra g0) (DslZlib.ib_extra b0))
                    ++ obuf_rangeA HA (hkeyA id 2) (clearedA (gzh_name g0) (DslZlib.ib_name b0))
                    ++ obuf_rangeA HA (hkeyA id 3) (clearedA (gzh_comment g0) (DslZlib.ib_comm b0)))
      by (unfold view_rangesA; cbv zeta; rewrite EL; reflexivity).
    assert (VID' : view_rangesA HA t' (id, b')
                   = obuf_rangeA HA (hkeyA id 1) (clearedA (gzh_extra g') (match gzh_extra g' with Some c => Some c | None => DslZlib.ib_extra b0 end))
                     ++ obuf_rangeA HA (hkeyA id 2) (clearedA (gzh_name g') (match gzh_name g' with Some c => Some c | None => DslZlib.ib_name b0 end))
                     ++ obuf_rangeA HA (hkeyA id 3) (clearedA (gzh_comment g') (match gzh_comment g' with Some c => Some c | None => DslZlib.ib_comm b0 end)))
      by (unfold view_rangesA; cbv zeta; rewrite HLS; reflexivity).
    apply (Permutation_count_occ rdecSA). intros x.
    unfold trep_rangesA. rewrite EBt, UI, EHt, EU, EI, EH, !flat_map_app. cbn [flat_map].
    rewrite (flat_views_otherSA HA t t' id g' ipre EHt NIp), (flat_views_otherSA HA t t' id g' ipost EHt NIq).
    rewrite VID, VID', HID, HSE. rewrite !count_occ_app.
    pose proof (field_countSA HA (hkeyA id 1) (gzh_extra g0) (gzh_extra g') (DslZlib.ib_extra b0) KE (proj1 IB0) x) as FE.
    pose proof (field_countSA HA (hkeyA id 2) (gzh_name g0) (gzh_name g') (DslZlib.ib_name b0) KN (proj1 (proj2 IB0)) x) as FN.
    pose proof (field_countSA HA (hkeyA id 3) (gzh_comment g0) (gzh_comment g') (DslZlib.ib_comm b0) KC (proj2 (proj2 IB0)) x) as FC.
    rewrite !count_occ_app in FE, FN, FC. cbv delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.ZtRepA.obuf_rangeA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.ZtRepA.clearedA obuf_rangeA clearedA] in FE,FN,FC |- *. lia.
  - intros Hnv.
    assert (B0 : b0 = DslZlib.ib_empty) by (unfold b0; apply ib_lookup_notinSA; exact Hnv).
    assert (V0 : view_rangesA HA t' (id, b') = []).
    { unfold view_rangesA. cbv zeta. rewrite HLS. unfold b'. rewrite B0.
      cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm DslZlib.ib_empty].
      destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); reflexivity. }
    unfold trep_rangesA. rewrite EBt, (ib_update_freshSA _ _ _ Hnv), EHt, EU, EH, !flat_map_app. cbn [flat_map].
    rewrite (flat_views_otherSA HA t t' id g' (DslZlibS.zt_ibufs t) EHt Hnv), V0.
    apply sublA_app; [apply sublA_refl|]. rewrite !app_nil_r. apply sublA_app; [apply sublA_refl|].
    apply sublA_app; [apply sublA_refl|]. apply sublA_app; [| apply sublA_refl].
    exact (head_ranges_keptSA HA id g0 g' (conj KE (conj KN (conj KC (conj M1 (conj M2 M3)))))).
Qed.

 
Lemma tfpA_put_sync_subA : forall m t LA HA id g' a, trepA m t LA HA -> In id (map fst (DslZlibS.zt_heads t)) ->
  ZtSyncA.bufs_keptA (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
  tfpA (put_syncA t id g') LA HA a -> tfpA t LA HA a.
Proof.
  intros m t LA HA id g' a TR Hid BK [IH|(r & Hr & Ra)]; [left; exact IH| right; exists r; split; [| exact Ra]].
  destruct (trep_rangesA_put_syncA m t LA HA id g' TR Hid BK) as [PV PN].
  destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv].
  - eapply Permutation_in; [symmetry; exact (PV Hv)| exact Hr].
  - exact (sublA_incl _ _ r (PN Hnv) Hr).
Qed.

 
 
 
Theorem trepA_head_put_sync_ok : TREP_HEAD_PUT_SYNC_A.
Proof.
  intros m m' t LA HA id g' TR AP Hid HIV BK HN KP.
  pose proof TR as (IH & WR & HR & ND & VP & RA & IB & VR & NDV).
  assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x ->
               (forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= x < fst r + snd r)) -> m' (Mem.wa x) = m (Mem.wa x))
    by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
  set (b0 := DslZlib.ib_lookup (DslZlibS.zt_ibufs t) id) in *.
  set (b' := DslZlib.ib_sync b0 g') in *.
  set (t' := put_syncA t id g').
  assert (EHt : DslZlibS.zt_heads t' = DslZlib.hd_update (DslZlibS.zt_heads t) id g') by reflexivity.
  assert (EBt : DslZlibS.zt_ibufs t' = DslZlib.ib_update (DslZlibS.zt_ibufs t) id b') by reflexivity.
  destruct (hd_splitA (DslZlibS.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof BK as BK0. rewrite EL in BK0. destruct BK0 as (KE & KN & KC & M1 & M2 & M3).
  assert (HLS : DslZlib.hd_lookup (DslZlibS.zt_heads t') id = g') by (rewrite EHt; apply hd_lookup_update_sameA).
  assert (HLO : forall i, i <> id -> DslZlib.hd_lookup (DslZlibS.zt_heads t') i = DslZlib.hd_lookup (DslZlibS.zt_heads t) i)
    by (intros i NE; rewrite EHt; apply hd_lookup_update_otherA; exact NE).
   
  assert (IB0 : In id (map fst (DslZlibS.zt_ibufs t)) ->
                (forall l, gzh_extra g0 = Some l -> DslZlib.ib_extra b0 = Some l)
                /\ (forall l, gzh_name g0 = Some l -> DslZlib.ib_name b0 = Some l)
                /\ (forall l, gzh_comment g0 = Some l -> DslZlib.ib_comm b0 = Some l)).
  { intros Hv. pose proof (IB id b0 (ib_lookup_inSA _ _ Hv)) as X. cbv zeta in X. rewrite EL in X. exact X. }
   
  set (S := match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end).
  set (W := match sc_win_blkA LA with Some b => [(ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end
              ++ flat_map (view_rangesA HA t) (DslZlibS.zt_ibufs t)).
  set (Hpre := flat_map (head_rangesA HA) pre). set (Hpost := flat_map (head_rangesA HA) post).
  set (R1 := obuf_rangeA HA (hkeyA id 1) (gzh_extra g0)). set (R2 := obuf_rangeA HA (hkeyA id 2) (gzh_name g0)).
  set (R3 := obuf_rangeA HA (hkeyA id 3) (gzh_comment g0)).
  assert (ETR : trep_rangesA t LA HA = (W ++ Hpre) ++ (S ++ R1 ++ R2 ++ R3) ++ Hpost).
  { unfold trep_rangesA, W, Hpre, Hpost, S, R1, R2, R3. rewrite EH, flat_map_app. cbn [flat_map]. unfold head_rangesA.
    rewrite !app_assoc. reflexivity. }
  assert (HSUB : forall r, In r (head_rangesA HA (id, g')) -> In r (S ++ R1 ++ R2 ++ R3)).
  { intros r Hr. apply (sublA_incl _ _ r (head_ranges_keptSA HA id g0 g' (conj KE (conj KN (conj KC (conj M1 (conj M2 M3)))))) Hr). }
   
  assert (FRm : forall r x, In r ((W ++ Hpre) ++ Hpost) -> 0 <= x < 2^64 -> fst r <= x < fst r + snd r ->
                  m' (Mem.wa x) = m (Mem.wa x)).
  { intros r x Hr Hx0 Hx. apply AG; [exact Hx0| |].
    - apply (tfpA_of_range t LA HA r x); [| exact Hx]. rewrite ETR. apply in_app_or in Hr. apply in_or_app.
      destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr].
    - intros r' Hr' Hx'. rewrite ETR in RA. exact (apart_app_midA _ _ _ r' r x RA (HSUB r' Hr') Hr Hx' Hx). }
  assert (INW : forall r, In r W -> In r ((W ++ Hpre) ++ Hpost)) by (intros r Hr; apply in_or_app; left; apply in_or_app; left; exact Hr).
  assert (MF : map fst (DslZlib.hd_update (DslZlibS.zt_heads t) id g') = map fst (DslZlibS.zt_heads t))
    by (apply map_fst_updateA; exact Hid).
   
  assert (CLR : forall k (o o' : option (list Z)) (Rk : list (Z * Z)) P Q,
            (S ++ R1 ++ R2 ++ R3) = P ++ Rk ++ Q -> Rk = obuf_rangeA HA (hkeyA id k) o ->
            (forall r, In r (head_rangesA HA (id, g')) -> In r (P ++ Q)) ->
            obuf_cellsA m LA HA (hkeyA id k) o -> obuf_cellsA m' LA HA (hkeyA id k) o).
  { intros k o o' Rk P Q ESEG ERk HPQ OC. apply (obuf_cellsA_frame m m' LA HA (hkeyA id k) o OC). intros x Hx0 (r & Hr & Hx).
    apply AG; [exact Hx0| |].
    - apply (tfpA_of_range t LA HA r x); [| exact Hx]. rewrite ETR, ESEG. apply in_or_app; right. apply in_or_app; left.
      apply in_or_app; right. apply in_or_app; left. rewrite ERk. exact Hr.
    - intros r' Hr' Hx'. rewrite ETR, ESEG in RA. rewrite <- ERk in Hr.
      apply (seg_apartSA ((W ++ Hpre) ++ (P ++ Rk ++ Q) ++ Hpost) ((W ++ Hpre) ++ P) Rk (Q ++ Hpost) r x
               ltac:(rewrite !app_assoc; reflexivity) RA Hr Hx r'); [| exact Hx'].
      destruct (in_app_or _ _ _ (HPQ r' Hr')) as [X|X]; apply in_or_app; [left; apply in_or_app; right; exact X| right; apply in_or_app; left; exact X]. }
  assert (HEAD0 : head_repA m LA HA (id, g0)) by (apply (proj1 (Forall_forall _ _) HR); rewrite EH; apply in_or_app; right; left; reflexivity).
  assert (HSE : head_rangesA HA (id, g') = S ++ obuf_rangeA HA (hkeyA id 1) (gzh_extra g') ++ obuf_rangeA HA (hkeyA id 2) (gzh_name g')
                                          ++ obuf_rangeA HA (hkeyA id 3) (gzh_comment g')) by reflexivity.
  assert (OBN : forall key, obuf_rangeA HA key None = []) by reflexivity.
   
  assert (VNEW : forall (k : Z) (gf : gz_header -> option (list Z)) (bf : DslZlib.ibufs -> option (list Z)) P Q,
            (S ++ R1 ++ R2 ++ R3) = P ++ obuf_rangeA HA (hkeyA id k) (gf g0) ++ Q ->
            ZtSyncA.buf_keptA (gf g0) (gf g') ->
            (gf g' = None -> forall r, In r (head_rangesA HA (id, g')) -> In r (P ++ Q)) ->
            (In id (map fst (DslZlibS.zt_ibufs t)) -> forall l, gf g0 = Some l -> bf b0 = Some l) ->
            (~ In id (map fst (DslZlibS.zt_ibufs t)) -> bf b0 = None) ->
            obuf_cellsA m LA HA (hkeyA id k) (gf g0) ->
            (In id (map fst (DslZlibS.zt_ibufs t)) -> obuf_cellsA m LA HA (hkeyA id k) (clearedA (gf g0) (bf b0))) ->
            (forall r, In r (obuf_rangeA HA (hkeyA id k) (clearedA (gf g0) (bf b0))) -> In r W) ->
            obuf_cellsA m' LA HA (hkeyA id k) (clearedA (gf g') (match gf g' with Some c => Some c | None => bf b0 end))).
  { intros k gf bf P Q ESEG KF HPQ IBF NBF OCH OCV VW.
    destruct (gf g') as [l'|] eqn:Eg'; [exact I|]. cbn [clearedA].
    destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv]; [| rewrite (NBF Hnv); exact I].
    destruct (gf g0) as [l|] eqn:Eg0.
    - rewrite (IBF Hv l eq_refl). apply (CLR k (Some l) None (obuf_rangeA HA (hkeyA id k) (Some l)) P Q ESEG eq_refl (HPQ eq_refl) OCH).
    - specialize (OCV Hv). cbn [clearedA] in OCV, VW. apply (obuf_cellsA_frame m m' LA HA (hkeyA id k) (bf b0) OCV).
      intros x Hx0 (r & Hr & Hx). exact (FRm r x (INW r (VW r Hr)) Hx0 Hx). }
  assert (OV : In id (map fst (DslZlibS.zt_ibufs t)) ->
               obuf_cellsA m LA HA (hkeyA id 1) (clearedA (gzh_extra g0) (DslZlib.ib_extra b0))
               /\ obuf_cellsA m LA HA (hkeyA id 2) (clearedA (gzh_name g0) (DslZlib.ib_name b0))
               /\ obuf_cellsA m LA HA (hkeyA id 3) (clearedA (gzh_comment g0) (DslZlib.ib_comm b0))).
  { intros Hv. pose proof (proj1 (Forall_forall _ _) VR _ (ib_lookup_inSA _ _ Hv)) as X. unfold view_repA in X. cbv zeta in X.
    rewrite EL in X. exact X. }
  assert (VWid : forall r, In r (view_rangesA HA t (id, b0)) -> In id (map fst (DslZlibS.zt_ibufs t)) -> In r W).
  { intros r Hr Hv. unfold W. apply in_or_app. right. apply in_flat_map. exists (id, b0). split; [exact (ib_lookup_inSA _ _ Hv)| exact Hr]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  -  
    destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
    + eapply ihdr_cellsA_keep; [exact RW|]. intros x Hx0 HI.
      apply AG; [exact Hx0| left; exact HI|]. intros r Hr Hxr. exact (AP x (head_rangeA_arena m' LA HA (id, g') r x HN Hr Hxr) HI).
    + unfold hviewA in *. change (DslZlibS.zt_ihdr t') with (DslZlibS.zt_ihdr t). rewrite EHt, EBt.
      destruct (DslZlibS.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
      destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      rewrite MF. split; [exact I1|]. split; [exact I2|].
      destruct (Z.eq_dec (DslZlibS.zt_ihdr t) id) as [E|NE].
      * pose proof (IB0 (HIV E)) as (IE & INn & IC). rewrite E in I3, I4, I5, I6, I7, I8 |- *.
        rewrite hd_lookup_update_sameA, ib_lookup_update_sameSA.
        rewrite EL in I3, I4, I5, I6, I7, I8. fold b0 in I3, I4, I5, I8. unfold b'.
        cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in I3, I4, I5, I8 |- *.
        destruct I8 as (I8 & L1 & L2 & L3).
        split; [exact (sync_ptr_keptSA HA _ _ _ _ _ KE IE I3)|]. split; [exact (sync_ptr_keptSA HA _ _ _ _ _ KN INn I4)|].
        split; [exact (sync_ptr_keptSA HA _ _ _ _ _ KC IC I5)|].
        split; [rewrite M1; exact I6|]. split; [rewrite M2; exact I7|]. split; [rewrite M3; exact I8|].
        split; [exact (sync_len_keptSA _ _ _ _ KE IE L1)|].
        split; [exact (sync_len_keptSA _ _ _ _ KN INn L2)| exact (sync_len_keptSA _ _ _ _ KC IC L3)].
      * rewrite hd_lookup_update_otherA by exact NE. rewrite ib_lookup_update_otherA by exact NE. tauto.
  -  
    apply (win_repA_proj m' t); [reflexivity|].
    destruct (proj2 WR) as (b & Eb & _). apply (win_repA_frame m m' t LA b WR Eb). intros x Hx0 Hx.
    apply (FRm (ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)); [| exact Hx0| cbn [fst snd]; lia].
    apply INW. unfold W. rewrite Eb. left. reflexivity.
  -  
    rewrite EHt, EU. rewrite EH in HR.
    apply Forall_app in HR. destruct HR as [HRp HRq]. apply Forall_cons_iff in HRq. destruct HRq as [_ HRq'].
    apply Forall_app. split; [| constructor; [exact HN|]].
    + apply Forall_forall. intros e He. apply (head_repA_frame m m' LA HA e (proj1 (Forall_forall _ _) HRp e He)).
      intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
      apply in_or_app. left. apply in_or_app. right. apply in_flat_map. exists e. auto.
    + apply Forall_forall. intros e He. apply (head_repA_frame m m' LA HA e (proj1 (Forall_forall _ _) HRq' e He)).
      intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
      apply in_or_app. right. apply in_flat_map. exists e. auto.
  - rewrite EHt, MF. exact ND.
  -  
    intros i b Hin. rewrite EBt in Hin.
    destruct (ib_update_inA _ _ _ _ _ Hin) as [[-> ->]|H]; [exact (heads_posA m LA HA _ id HR Hid)| exact (VP i b H)].
  -  
    destruct (trep_rangesA_put_syncA m t LA HA id g' TR Hid BK) as [PV PN].
    destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv].
    + exact (apart_permSA _ _ (PV Hv) RA).
    + exact (apart_sublA _ _ (PN Hnv) RA).
  -  
    intros i b Hin. rewrite EBt in Hin. rewrite EHt.
    destruct (ib_update_in_ndSA _ _ _ _ _ NDV Hin) as [[-> ->]|[NE Hold]].
    + rewrite hd_lookup_update_sameA. unfold b'. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
      split; [intros l E; rewrite E; reflexivity|]. split; intros l E; rewrite E; reflexivity.
    + rewrite hd_lookup_update_otherA by exact NE. exact (IB i b Hold).
  -  
    apply Forall_forall. intros [i b] Hin. rewrite EBt in Hin.
    destruct (ib_update_in_ndSA _ _ _ _ _ NDV Hin) as [[-> ->]|[NE Hold]].
    + unfold view_repA. rewrite HLS. unfold b'. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
      destruct HEAD0 as (_ & _ & OE & ON & OC).
      split; [| split].
      * apply (VNEW 1 gzh_extra DslZlib.ib_extra S (R2 ++ R3)); [reflexivity| exact KE| | | | exact OE| | ].
        -- intros Eg' r Hr. rewrite HSE, Eg', OBN in Hr. apply (sublA_incl _ _ r (sublA_app _ _ _ _ (sublA_refl S)
              (sublA_app _ _ _ _ (obuf_range_keptSA HA _ _ _ KN) (obuf_range_keptSA HA _ _ _ KC))) Hr).
        -- intros Hv l E. exact (proj1 (IB0 Hv) l E).
        -- intros Hnv. unfold b0. rewrite ib_lookup_notinSA by exact Hnv. reflexivity.
        -- intros Hv. exact (proj1 (OV Hv)).
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; left; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_extra g0); destruct Hr.
      * apply (VNEW 2 gzh_name DslZlib.ib_name (S ++ R1) R3); [unfold R1, R2, R3; rewrite !app_assoc; reflexivity| exact KN| | | | exact ON| | ].
        -- intros Eg' r Hr. rewrite HSE, Eg', OBN in Hr. rewrite <- app_assoc.
           exact (sublA_incl _ _ r (sublA_app _ _ _ _ (sublA_refl S)
              (sublA_app _ _ _ _ (obuf_range_keptSA HA _ _ _ KE) (obuf_range_keptSA HA _ _ _ KC))) Hr).
        -- intros Hv l E. exact (proj1 (proj2 (IB0 Hv)) l E).
        -- intros Hnv. unfold b0. rewrite ib_lookup_notinSA by exact Hnv. reflexivity.
        -- intros Hv. exact (proj1 (proj2 (OV Hv))).
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; right; apply in_or_app; left; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_name g0); destruct Hr.
      * apply (VNEW 3 gzh_comment DslZlib.ib_comm (S ++ R1 ++ R2) []); [unfold R1, R2, R3; rewrite !app_assoc, app_nil_r; reflexivity| exact KC| | | | exact OC| | ].
        -- intros Eg' r Hr. rewrite HSE, Eg', OBN, app_nil_r in Hr. rewrite app_nil_r.
           apply (sublA_incl _ _ r (sublA_app _ _ _ _ (sublA_refl S)
              (sublA_app _ _ _ _ (obuf_range_keptSA HA _ _ _ KE) (obuf_range_keptSA HA _ _ _ KN))) Hr).
        -- intros Hv l E. exact (proj2 (proj2 (IB0 Hv)) l E).
        -- intros Hnv. unfold b0. rewrite ib_lookup_notinSA by exact Hnv. reflexivity.
        -- intros Hv. exact (proj2 (proj2 (OV Hv))).
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlibS.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; right; apply in_or_app; right; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_comment g0); destruct Hr.
    + pose proof (proj1 (Forall_forall _ _) VR _ Hold) as VE.
      assert (VE' : view_repA m' LA HA t (i, b)).
      { apply (view_repA_frame m m' LA HA t (i, b) VE). intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
        apply INW. unfold W. apply in_or_app. right. apply in_flat_map. exists (i, b). auto. }
      unfold view_repA in *. rewrite HLO by exact NE. exact VE'.
  - rewrite EBt. exact (nodup_ib_updateA _ id b' NDV).
Qed.
