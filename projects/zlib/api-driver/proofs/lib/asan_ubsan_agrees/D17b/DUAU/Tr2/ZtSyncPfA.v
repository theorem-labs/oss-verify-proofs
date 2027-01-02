(*                      (                        , A_refileIP's import closure; api r2         , lps         ): the AU KIT
                             = the RELABEL (                                      ; paths only) of            's placed
   ASan r2 D17b/DUA/Tr2/ZtSyncPfA.v (0 replay lines; no image literal). Same names and statements. The ASan header follows. *)
(*                        (              import chain,                  ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/ZtSyncPfA.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/ZtSyncPfA.v (0 replay lines),
   unchanged: no image literal. Same names. *)
(*         (ASan arm 20's header write-back, r0           ,          ): THE PROOF of DUA/ZtSyncA.TREP_HEAD_PUT_SYNC_A
   for the concrete trepA / tfpA (DUA/ZtRepA), the port of unit-d's DU/ZtSyncU.trep_head_put_sync_ok onto mmap-port's
   DUA/ZtLawsPfA (the keepsA frame, agreement below 2^64, as trepA_head_put_ok). One change of substance from U, as in
   ZtLawsPfA: ZtRepA's trepA has "view ids are positive" (route 1) in place of ZtRepU's HA-key conjunct; the write-back's
   view id is a header id, positive by heads_posA.
   Also [trep_rangesA_put_syncA] (the range list after the write-back is a permutation of the old one when the header
   has a view, a sublist when it has none) and its corollary [tfpA_put_sync_subA] (the footprint only shrinks; U's
   U_infpush.tfp_put_sync_sub), which the library's apartness facts need. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA ZtRepLawsA ZtLawsPfA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Notation ab3_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr.

(* ===================================================================== *)
(** ** the views' list around the header's id                            *)
(* ===================================================================== *)
Lemma ib_splitSA : forall (l : list (Z * DslZlib.ibufs)) id b', In id (map fst l) ->
  exists pre b0 post, l = pre ++ (id, b0) :: post /\ ~ In id (map fst pre) /\ DslZlib.ib_lookup l id = b0
    /\ DslZlib.ib_update l id b' = pre ++ (id, b') :: post.
Proof.
  induction l as [|[i x] l IH]; intros id b' Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec i id) as [<-|NE].
  - exists [], x, l. split; [reflexivity| split; [intros []| split; reflexivity]].
  - destruct Hin as [E|Hin]; [congruence|].
    destruct (IH id b' Hin) as (pre & b0 & post & E & NI & L & U).
    exists ((i, x) :: pre), b0, post. split; [rewrite E; reflexivity|]. split; [cbn; intros [E'|E']; [congruence| exact (NI E')]|].
    split; [exact L| rewrite U; reflexivity].
Qed.
Lemma ib_lookup_notinSA : forall (l : list (Z * DslZlib.ibufs)) id, ~ In id (map fst l) -> DslZlib.ib_lookup l id = DslZlib.ib_empty.
Proof.
  induction l as [|[i x] l IH]; intros id NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. apply IH. intros H. apply NI. right. exact H.
Qed.
Lemma ib_update_freshSA : forall (l : list (Z * DslZlib.ibufs)) id b, ~ In id (map fst l) -> DslZlib.ib_update l id b = l ++ [(id, b)].
Proof.
  induction l as [|[i x] l IH]; intros id b NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.
Lemma ib_lookup_inSA : forall (l : list (Z * DslZlib.ibufs)) id, In id (map fst l) -> In (id, DslZlib.ib_lookup l id) l.
Proof.
  intros l id Hin. destruct (ib_splitSA l id DslZlib.ib_empty Hin) as (pre & b0 & post & E & _ & L & _).
  rewrite L, E. apply in_or_app. right. left. reflexivity.
Qed.
Lemma ib_lookup_update_sameSA : forall (l : list (Z * DslZlib.ibufs)) id b, DslZlib.ib_lookup (DslZlib.ib_update l id b) id = b.
Proof.
  induction l as [|[k x] l IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id); [congruence| apply IH].
Qed.
(** [NoDup] is stdpp's (as in ZtRepA); the proof goes through Stdlib's *)
Lemma ib_update_in_ndSA : forall (l : list (Z * DslZlib.ibufs)) id b i b', NoDup (map fst l) ->
  In (i, b') (DslZlib.ib_update l id b) -> (i = id /\ b' = b) \/ (i <> id /\ In (i, b') l).
Proof.
  intros l id b i b' ND. apply NoDup_ListNoDup in ND. revert ND. induction l as [|[k x] l IH]; intros ND H.
  - cbn in H. destruct H as [E|[]]. injection E as -> ->. left. auto.
  - cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NK ND]. cbn in H.
    destruct (Z.eqb_spec k id) as [<-|NE].
    + destruct H as [E|H]; [injection E as -> ->; left; auto|].
      right. split; [intros ->; apply NK; apply in_map_iff; exists (k, b'); auto| right; exact H].
    + destruct H as [E|H]; [injection E as -> ->; right; split; [exact NE| left; reflexivity]|].
      destruct (IH ND H) as [P|[P1 P2]]; [left; exact P| right; split; [exact P1| right; exact P2]].
Qed.

(* ===================================================================== *)
(** ** kept buffers: ranges and the saved pointers                       *)
(* ===================================================================== *)
Lemma obuf_range_keptSA : forall HA key o o', ZtSyncA.buf_keptA o o' -> sublA (obuf_rangeA HA key o') (obuf_rangeA HA key o).
Proof.
  intros HA key o [l'|] K; [| apply sublA_nil_l].
  destruct K as (l & -> & EL). unfold obuf_rangeA. destruct (HA key); [rewrite EL; apply sublA_refl| apply sublA_refl].
Qed.
Lemma head_ranges_keptSA : forall HA id g g', ZtSyncA.bufs_keptA g g' -> sublA (head_rangesA HA (id, g')) (head_rangesA HA (id, g)).
Proof.
  intros HA id g g' (KE & KN & KC & _). unfold head_rangesA.
  apply sublA_app; [apply sublA_refl|]. apply sublA_app; [apply obuf_range_keptSA; exact KE|].
  apply sublA_app; apply obuf_range_keptSA; assumption.
Qed.
Lemma sync_ptr_keptSA : forall HA key (o o' v : option (list Z)) p, ZtSyncA.buf_keptA o o' -> (forall l, o = Some l -> v = Some l) ->
  obuf_ptrA HA key (match o with Some c => Some c | None => v end) p ->
  obuf_ptrA HA key (match o' with Some c => Some c | None => match o' with Some c => Some c | None => v end end) p.
Proof.
  intros HA key [l|] [l'|] v p K IBv H; cbn in K |- *.
  - exact H.
  - rewrite (IBv l eq_refl). exact H.
  - destruct K as (l & E & _). discriminate E.
  - exact H.
Qed.
Lemma sync_len_keptSA : forall (o o' v : option (list Z)) cap, ZtSyncA.buf_keptA o o' -> (forall l, o = Some l -> v = Some l) ->
  (forall l, match o with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap) ->
  (forall l, match o' with Some c => Some c | None => match o' with Some c => Some c | None => v end end = Some l ->
             Z.of_nat (length l) = cap).
Proof.
  intros [l0|] [l'|] v cap K IBv H l E; cbn in K, E.
  - destruct K as (l1 & E1 & EL). injection E1 as <-. injection E as <-. rewrite EL. apply (H l0 eq_refl).
  - rewrite (IBv l0 eq_refl) in E. injection E as <-. apply (H l0 eq_refl).
  - destruct K as (l1 & E1 & _). discriminate E1.
  - exact (H l E).
Qed.

(** *** the count of each range in one field's view part and header part *)
Definition rdecSA (a b : Z * Z) : {a = b} + {a <> b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Lemma field_countSA : forall HA key (o o' v : option (list Z)), ZtSyncA.buf_keptA o o' -> (forall l, o = Some l -> v = Some l) ->
  forall x,
  count_occ rdecSA (obuf_rangeA HA key (clearedA o' (match o' with Some c => Some c | None => v end)) ++ obuf_rangeA HA key o') x
  = count_occ rdecSA (obuf_rangeA HA key (clearedA o v) ++ obuf_rangeA HA key o) x.
Proof.
  intros HA key [l|] [l'|] v K IBv x; cbn [clearedA] in *.
  - destruct K as (l0 & E & EL). injection E as <-. unfold obuf_rangeA at 2 4. destruct (HA key); [rewrite EL|]; reflexivity.
  - rewrite (IBv l eq_refl). rewrite !count_occ_app. unfold obuf_rangeA. destruct (HA key); cbn; lia.
  - destruct K as (l0 & E & _). discriminate E.
  - reflexivity.
Qed.

(** *** views of ids other than the header's are unchanged by the write-back *)
Lemma flat_views_otherSA : forall HA t t' id g' l, DslZlib.zt_heads t' = DslZlib.hd_update (DslZlib.zt_heads t) id g' ->
  ~ In id (map fst l) -> flat_map (view_rangesA HA t') l = flat_map (view_rangesA HA t) l.
Proof.
  intros HA t t' id g' l E NI. induction l as [|[i b] r IH]; cbn [flat_map]; [reflexivity|].
  cbn in NI. assert (NE : i <> id) by (intros ->; apply NI; left; reflexivity).
  rewrite IH by (intros H; apply NI; right; exact H). f_equal.
  unfold view_rangesA. rewrite E, hd_lookup_update_otherA by exact NE. reflexivity.
Qed.

(** two segments of an apart list: a range of the middle one misses every range of the outer ones *)
Lemma seg_apartSA : forall L A B C r x, L = A ++ B ++ C -> ranges_apartA L -> In r B -> fst r <= x < fst r + snd r ->
  forall r', In r' (A ++ C) -> ~ (fst r' <= x < fst r' + snd r').
Proof. intros L A B C r x -> RA Hr Hx r' Hr' Hx'. exact (apart_app_midA A B C r r' x RA Hr Hr' Hx Hx'). Qed.

Lemma apart_permSA : forall l l', Permutation l l' -> ranges_apartA l -> ranges_apartA l'.
Proof.
  intros l l' P. induction P; intros RA.
  - exact RA.
  - apply (proj1 (apart_consA _ _)) in RA. destruct RA as [F RA]. apply (proj2 (apart_consA _ _)).
    split; [| exact (IHP RA)].
    apply Forall_forall. intros y Hy. apply (proj1 (Forall_forall _ _) F). eapply Permutation_in; [symmetry; exact P| exact Hy].
  - apply (proj1 (apart_consA _ _)) in RA. destruct RA as [F1 RA]. apply (proj1 (apart_consA _ _)) in RA. destruct RA as [F2 RA].
    inversion F1 as [|y0 l0 Dyx F1']; subst.
    apply (proj2 (apart_consA _ _)). split; [constructor; [unfold disjA in *; lia| exact F2]|].
    apply (proj2 (apart_consA _ _)). split; [exact F1'| exact RA].
  - exact (IHP2 (IHP1 RA)).
Qed.

(* ===================================================================== *)
(** ** the range list after the write-back                               *)
(* ===================================================================== *)
(** with a view, the cleared buffers move from the header's part to the view's (a permutation); without one, they
    leave (a sublist) *)
Lemma trep_rangesA_put_syncA : forall m t LA HA id g', trepA m t LA HA -> In id (map fst (DslZlib.zt_heads t)) ->
  ZtSyncA.bufs_keptA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
  (In id (map fst (DslZlib.zt_ibufs t)) ->
     Permutation (trep_rangesA t LA HA) (trep_rangesA (ZtSyncA.put_syncA t id g') LA HA))
  /\ (~ In id (map fst (DslZlib.zt_ibufs t)) ->
     sublA (trep_rangesA (ZtSyncA.put_syncA t id g') LA HA) (trep_rangesA t LA HA)).
Proof.
  intros m t LA HA id g' (_ & _ & _ & _ & _ & _ & IB & _ & NDV) Hid BK.
  set (b0 := DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) in *.
  set (b' := DslZlib.ib_sync b0 g') in *.
  set (t' := ZtSyncA.put_syncA t id g').
  assert (EHt : DslZlib.zt_heads t' = DslZlib.hd_update (DslZlib.zt_heads t) id g') by reflexivity.
  assert (EBt : DslZlib.zt_ibufs t' = DslZlib.ib_update (DslZlib.zt_ibufs t) id b') by reflexivity.
  destruct (hd_splitA (DslZlib.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof BK as BK0. rewrite EL in BK0. destruct BK0 as (KE & KN & KC & M1 & M2 & M3).
  assert (HLS : DslZlib.hd_lookup (DslZlib.zt_heads t') id = g') by (rewrite EHt; apply hd_lookup_update_sameA).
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
    destruct (ib_splitSA (DslZlib.zt_ibufs t) id b' Hv) as (ipre & b0' & ipost & EI & NIp & LI & UI).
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
    rewrite !count_occ_app in FE, FN, FC. lia.
  - intros Hnv.
    assert (B0 : b0 = DslZlib.ib_empty) by (unfold b0; apply ib_lookup_notinSA; exact Hnv).
    assert (V0 : view_rangesA HA t' (id, b') = []).
    { unfold view_rangesA. cbv zeta. rewrite HLS. unfold b'. rewrite B0.
      cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm DslZlib.ib_empty].
      destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); reflexivity. }
    unfold trep_rangesA. rewrite EBt, (ib_update_freshSA _ _ _ Hnv), EHt, EU, EH, !flat_map_app. cbn [flat_map].
    rewrite (flat_views_otherSA HA t t' id g' (DslZlib.zt_ibufs t) EHt Hnv), V0.
    apply sublA_app; [apply sublA_refl|]. rewrite !app_nil_r. apply sublA_app; [apply sublA_refl|].
    apply sublA_app; [apply sublA_refl|]. apply sublA_app; [| apply sublA_refl].
    exact (head_ranges_keptSA HA id g0 g' (conj KE (conj KN (conj KC (conj M1 (conj M2 M3)))))).
Qed.

(** the footprint only shrinks (U's U_infpush.tfp_put_sync_sub) *)
Lemma tfpA_put_sync_subA : forall m t LA HA id g' a, trepA m t LA HA -> In id (map fst (DslZlib.zt_heads t)) ->
  ZtSyncA.bufs_keptA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
  tfpA (ZtSyncA.put_syncA t id g') LA HA a -> tfpA t LA HA a.
Proof.
  intros m t LA HA id g' a TR Hid BK [IH|(r & Hr & Ra)]; [left; exact IH| right; exists r; split; [| exact Ra]].
  destruct (trep_rangesA_put_syncA m t LA HA id g' TR Hid BK) as [PV PN].
  destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv].
  - eapply Permutation_in; [symmetry; exact (PV Hv)| exact Hr].
  - exact (sublA_incl _ _ r (PN Hnv) Hr).
Qed.

(* ===================================================================== *)
(** ** THE LAW                                                           *)
(* ===================================================================== *)
Theorem trepA_head_put_sync_ok : ZtSyncA.TREP_HEAD_PUT_SYNC_A.
Proof.
  intros m m' t LA HA id g' TR AP Hid HIV BK HN KP.
  pose proof TR as (IH & WR & HR & ND & VP & RA & IB & VR & NDV).
  assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x ->
               (forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= x < fst r + snd r)) -> m' (Mem.wa x) = m (Mem.wa x))
    by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
  set (b0 := DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) in *.
  set (b' := DslZlib.ib_sync b0 g') in *.
  set (t' := ZtSyncA.put_syncA t id g').
  assert (EHt : DslZlib.zt_heads t' = DslZlib.hd_update (DslZlib.zt_heads t) id g') by reflexivity.
  assert (EBt : DslZlib.zt_ibufs t' = DslZlib.ib_update (DslZlib.zt_ibufs t) id b') by reflexivity.
  destruct (hd_splitA (DslZlib.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof BK as BK0. rewrite EL in BK0. destruct BK0 as (KE & KN & KC & M1 & M2 & M3).
  assert (HLS : DslZlib.hd_lookup (DslZlib.zt_heads t') id = g') by (rewrite EHt; apply hd_lookup_update_sameA).
  assert (HLO : forall i, i <> id -> DslZlib.hd_lookup (DslZlib.zt_heads t') i = DslZlib.hd_lookup (DslZlib.zt_heads t) i)
    by (intros i NE; rewrite EHt; apply hd_lookup_update_otherA; exact NE).
  (* with a view, it holds the header's buffers *)
  assert (IB0 : In id (map fst (DslZlib.zt_ibufs t)) ->
                (forall l, gzh_extra g0 = Some l -> DslZlib.ib_extra b0 = Some l)
                /\ (forall l, gzh_name g0 = Some l -> DslZlib.ib_name b0 = Some l)
                /\ (forall l, gzh_comment g0 = Some l -> DslZlib.ib_comm b0 = Some l)).
  { intros Hv. pose proof (IB id b0 (ib_lookup_inSA _ _ Hv)) as X. cbv zeta in X. rewrite EL in X. exact X. }
  (* the ranges: window ++ views, then the headers around id *)
  set (S := match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end).
  set (W := match sc_win_blkA LA with Some b => [(ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end
              ++ flat_map (view_rangesA HA t) (DslZlib.zt_ibufs t)).
  set (Hpre := flat_map (head_rangesA HA) pre). set (Hpost := flat_map (head_rangesA HA) post).
  set (R1 := obuf_rangeA HA (hkeyA id 1) (gzh_extra g0)). set (R2 := obuf_rangeA HA (hkeyA id 2) (gzh_name g0)).
  set (R3 := obuf_rangeA HA (hkeyA id 3) (gzh_comment g0)).
  assert (ETR : trep_rangesA t LA HA = (W ++ Hpre) ++ (S ++ R1 ++ R2 ++ R3) ++ Hpost).
  { unfold trep_rangesA, W, Hpre, Hpost, S, R1, R2, R3. rewrite EH, flat_map_app. cbn [flat_map]. unfold head_rangesA.
    rewrite !app_assoc. reflexivity. }
  assert (HSUB : forall r, In r (head_rangesA HA (id, g')) -> In r (S ++ R1 ++ R2 ++ R3)).
  { intros r Hr. apply (sublA_incl _ _ r (head_ranges_keptSA HA id g0 g' (conj KE (conj KN (conj KC (conj M1 (conj M2 M3)))))) Hr). }
  (* memory outside the header's segment, and in the old trep ranges, is kept *)
  assert (FRm : forall r x, In r ((W ++ Hpre) ++ Hpost) -> 0 <= x < 2^64 -> fst r <= x < fst r + snd r ->
                  m' (Mem.wa x) = m (Mem.wa x)).
  { intros r x Hr Hx0 Hx. apply AG; [exact Hx0| |].
    - apply (tfpA_of_range t LA HA r x); [| exact Hx]. rewrite ETR. apply in_app_or in Hr. apply in_or_app.
      destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr].
    - intros r' Hr' Hx'. rewrite ETR in RA. exact (apart_app_midA _ _ _ r' r x RA (HSUB r' Hr') Hr Hx' Hx). }
  assert (INW : forall r, In r W -> In r ((W ++ Hpre) ++ Hpost)) by (intros r Hr; apply in_or_app; left; apply in_or_app; left; exact Hr).
  assert (MF : map fst (DslZlib.hd_update (DslZlib.zt_heads t) id g') = map fst (DslZlib.zt_heads t))
    by (apply map_fst_updateA; exact Hid).
  (* a CLEARED buffer of g0 keeps its bytes *)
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
  (* the view's new buffers: what the header cleared, from the header's old cells or the old view's *)
  assert (VNEW : forall (k : Z) (gf : gz_header -> option (list Z)) (bf : DslZlib.ibufs -> option (list Z)) P Q,
            (S ++ R1 ++ R2 ++ R3) = P ++ obuf_rangeA HA (hkeyA id k) (gf g0) ++ Q ->
            ZtSyncA.buf_keptA (gf g0) (gf g') ->
            (gf g' = None -> forall r, In r (head_rangesA HA (id, g')) -> In r (P ++ Q)) ->
            (In id (map fst (DslZlib.zt_ibufs t)) -> forall l, gf g0 = Some l -> bf b0 = Some l) ->
            (~ In id (map fst (DslZlib.zt_ibufs t)) -> bf b0 = None) ->
            obuf_cellsA m LA HA (hkeyA id k) (gf g0) ->
            (In id (map fst (DslZlib.zt_ibufs t)) -> obuf_cellsA m LA HA (hkeyA id k) (clearedA (gf g0) (bf b0))) ->
            (forall r, In r (obuf_rangeA HA (hkeyA id k) (clearedA (gf g0) (bf b0))) -> In r W) ->
            obuf_cellsA m' LA HA (hkeyA id k) (clearedA (gf g') (match gf g' with Some c => Some c | None => bf b0 end))).
  { intros k gf bf P Q ESEG KF HPQ IBF NBF OCH OCV VW.
    destruct (gf g') as [l'|] eqn:Eg'; [exact I|]. cbn [clearedA].
    destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv]; [| rewrite (NBF Hnv); exact I].
    destruct (gf g0) as [l|] eqn:Eg0.
    - rewrite (IBF Hv l eq_refl). apply (CLR k (Some l) None (obuf_rangeA HA (hkeyA id k) (Some l)) P Q ESEG eq_refl (HPQ eq_refl) OCH).
    - specialize (OCV Hv). cbn [clearedA] in OCV, VW. apply (obuf_cellsA_frame m m' LA HA (hkeyA id k) (bf b0) OCV).
      intros x Hx0 (r & Hr & Hx). exact (FRm r x (INW r (VW r Hr)) Hx0 Hx). }
  assert (OV : In id (map fst (DslZlib.zt_ibufs t)) ->
               obuf_cellsA m LA HA (hkeyA id 1) (clearedA (gzh_extra g0) (DslZlib.ib_extra b0))
               /\ obuf_cellsA m LA HA (hkeyA id 2) (clearedA (gzh_name g0) (DslZlib.ib_name b0))
               /\ obuf_cellsA m LA HA (hkeyA id 3) (clearedA (gzh_comment g0) (DslZlib.ib_comm b0))).
  { intros Hv. pose proof (proj1 (Forall_forall _ _) VR _ (ib_lookup_inSA _ _ Hv)) as X. unfold view_repA in X. cbv zeta in X.
    rewrite EL in X. exact X. }
  assert (VWid : forall r, In r (view_rangesA HA t (id, b0)) -> In id (map fst (DslZlib.zt_ibufs t)) -> In r W).
  { intros r Hr Hv. unfold W. apply in_or_app. right. apply in_flat_map. exists (id, b0). split; [exact (ib_lookup_inSA _ _ Hv)| exact Hr]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - (* ihdr *)
    destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
    + eapply ihdr_cellsA_keep; [exact RW|]. intros x Hx0 HI.
      apply AG; [exact Hx0| left; exact HI|]. intros r Hr Hxr. exact (AP x (head_rangeA_arena m' LA HA (id, g') r x HN Hr Hxr) HI).
    + unfold hviewA in *. change (DslZlib.zt_ihdr t') with (DslZlib.zt_ihdr t). rewrite EHt, EBt.
      destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
      destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      rewrite MF. split; [exact I1|]. split; [exact I2|].
      destruct (Z.eq_dec (DslZlib.zt_ihdr t) id) as [E|NE].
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
  - (* window *)
    apply (win_repA_proj m' t); [reflexivity|].
    destruct (proj2 WR) as (b & Eb & _). apply (win_repA_frame m m' t LA b WR Eb). intros x Hx0 Hx.
    apply (FRm (ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)); [| exact Hx0| cbn [fst snd]; lia].
    apply INW. unfold W. rewrite Eb. left. reflexivity.
  - (* the headers *)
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
  - (* view ids positive: the write-back's id is a header id *)
    intros i b Hin. rewrite EBt in Hin.
    destruct (ib_update_inA _ _ _ _ _ Hin) as [[-> ->]|H]; [exact (heads_posA m LA HA _ id HR Hid)| exact (VP i b H)].
  - (* ranges: a permutation of the old list (with a view), a sublist of it (without) *)
    destruct (trep_rangesA_put_syncA m t LA HA id g' TR Hid BK) as [PV PN].
    destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv].
    + exact (apart_permSA _ _ (PV Hv) RA).
    + exact (apart_sublA _ _ (PN Hnv) RA).
  - (* the views' consistency *)
    intros i b Hin. rewrite EBt in Hin. rewrite EHt.
    destruct (ib_update_in_ndSA _ _ _ _ _ NDV Hin) as [[-> ->]|[NE Hold]].
    + rewrite hd_lookup_update_sameA. unfold b'. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
      split; [intros l E; rewrite E; reflexivity|]. split; intros l E; rewrite E; reflexivity.
    + rewrite hd_lookup_update_otherA by exact NE. exact (IB i b Hold).
  - (* the views' cells *)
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
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; left; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_extra g0); destruct Hr.
      * apply (VNEW 2 gzh_name DslZlib.ib_name (S ++ R1) R3); [unfold R1, R2, R3; rewrite !app_assoc; reflexivity| exact KN| | | | exact ON| | ].
        -- intros Eg' r Hr. rewrite HSE, Eg', OBN in Hr. rewrite <- app_assoc.
           exact (sublA_incl _ _ r (sublA_app _ _ _ _ (sublA_refl S)
              (sublA_app _ _ _ _ (obuf_range_keptSA HA _ _ _ KE) (obuf_range_keptSA HA _ _ _ KC))) Hr).
        -- intros Hv l E. exact (proj1 (proj2 (IB0 Hv)) l E).
        -- intros Hnv. unfold b0. rewrite ib_lookup_notinSA by exact Hnv. reflexivity.
        -- intros Hv. exact (proj1 (proj2 (OV Hv))).
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; right; apply in_or_app; left; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_name g0); destruct Hr.
      * apply (VNEW 3 gzh_comment DslZlib.ib_comm (S ++ R1 ++ R2) []); [unfold R1, R2, R3; rewrite !app_assoc, app_nil_r; reflexivity| exact KC| | | | exact OC| | ].
        -- intros Eg' r Hr. rewrite HSE, Eg', OBN, app_nil_r in Hr. rewrite app_nil_r.
           apply (sublA_incl _ _ r (sublA_app _ _ _ _ (sublA_refl S)
              (sublA_app _ _ _ _ (obuf_range_keptSA HA _ _ _ KE) (obuf_range_keptSA HA _ _ _ KN))) Hr).
        -- intros Hv l E. exact (proj2 (proj2 (IB0 Hv)) l E).
        -- intros Hnv. unfold b0. rewrite ib_lookup_notinSA by exact Hnv. reflexivity.
        -- intros Hv. exact (proj2 (proj2 (OV Hv))).
        -- intros r Hr. destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [Hv|Hnv].
           ++ apply (VWid r); [unfold view_rangesA; rewrite EL; apply in_or_app; right; apply in_or_app; right; exact Hr| exact Hv].
           ++ unfold b0 in Hr. rewrite ib_lookup_notinSA in Hr by exact Hnv. destruct (gzh_comment g0); destruct Hr.
    + pose proof (proj1 (Forall_forall _ _) VR _ Hold) as VE.
      assert (VE' : view_repA m' LA HA t (i, b)).
      { apply (view_repA_frame m m' LA HA t (i, b) VE). intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
        apply INW. unfold W. apply in_or_app. right. apply in_flat_map. exists (i, b). auto. }
      unfold view_repA in *. rewrite HLO by exact NE. exact VE'.
  - rewrite EBt. exact (nodup_ib_updateA _ id b' NDV).
Qed.
