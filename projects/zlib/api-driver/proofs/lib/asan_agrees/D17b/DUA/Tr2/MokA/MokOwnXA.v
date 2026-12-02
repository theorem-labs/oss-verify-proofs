(*                    (         piece (B), part 3, the owned blocks' allocator caps; DEV r0): [OWNX X st], the part of
   J3's OwnA.OWN_A that reads the allocator state only (qshape, achunk_wf, alloc_capA, the a_nres bound, the owned
   class bytes; O2-O6) at MokReqA / MokRoomA's caps, plus [secms] (a held large chunk's map is sec_map_size of its
   request) and the owned large map bytes under SEC_LIVE. MokRulesA's OWNA_A carries it (               item 3);
   owna_push / owna_pop keep it by the two lemmas below, from the call's result facts (apost's amalloc_post, fpost's
   afree_xpost), as J3's AMallocOwn.amallocD_STOT / AFreeOwn.afreeD_STOT do. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import OwnA J3CapSites AMallocOwn AFreeOwn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA MokReqA MokRoomA.
Import ListNotations.
Open Scope Z_scope.

(** a held large chunk's map is its request's sec_map_size *)
Definition secms (st : astate) : Prop :=
  Forall (fun ch => match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end) (achunks st).

Definition OWNX (X : list (aptr * Z)) (st : astate) : Prop :=
  qshape st /\ Forall achunk_wf (achunks st) /\ alloc_capA MokRoomA.ALLOC_CAP_A st
  /\ a_nres st <= CNT_CAP_A + QSEC + K_CHUNKS_BLOCK /\ prim_sizesA X <= PRIM_CAP_A
  /\ secms st /\ MokReqA.lsecA X <= MokReqA.SEC_LIVE.

Lemma Forall_incl_A : forall {T} (P : T -> Prop) l l', Forall P l -> incl l' l -> Forall P l'.
Proof. intros T P l l' H Hi. rewrite List.Forall_forall in *. intros x Hx. exact (H x (Hi x Hx)). Qed.

(** malloc: the new block joins X; the result facts are amalloc_post's *)
Lemma ownx_push : forall AV ATOP X st (r : astate * option aptr) n p,
  akeep st -> OWNX X st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  MokReqA.REQOK_A X n -> amalloc_post AV ATOP st n r -> snd r = Some p ->
  OWNX ((p, n) :: X) (fst r).
Proof.
  intros AV ATOP X st [st' r] n p HK (S1 & S2 & S3 & S4 & S5 & S6 & S7) HO HI HR HP Ep. cbn [fst snd] in *. subst r.
  destruct HR as (R1 & R2 & R3 & R4).
  destruct HP as (K1 & CV1 & NR1 & QL1 & QLB1 & QG1 & QGB1 & SR & NX & ch & LV & SZ & HCp & HCs).
  cbn [fst snd] in *. injection SR as ->.
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  assert (FR : (a_live st) !! (a_next st) = None).
  { destruct ((a_live st) !! (a_next st)) eqn:E; [|reflexivity]. apply Hfr in E. lia. }
  assert (WCH : achunk_wf ch).
  { split; [rewrite SZ; lia|]. destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl). split; [exact Hp| reflexivity].
    - destruct (HCs eq_refl) as (mb & -> & _). exact (MokReqA.sec_big_A n ltac:(lia) Hp). }
  assert (MCH : match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end).
  { destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl). exact I.
    - destruct (HCs eq_refl) as (mb & -> & _). reflexivity. }
  pose proof (achunks_insert st st' (a_next st) ch FR LV QL1 QG1) as PA.
  assert (HPX : forall x, In x X -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (HI q m Hx) as (chq & Lq & Sq). apply prim_bytes_le_any.
    destruct (live_wf _ _ _ S2 Lq) as (Wq & _). lia. }
  split; [exact (qshape_queues st st' QL1 QG1 S1)|].
  split; [eapply Permutation_Forall; [apply Permutation_sym; exact PA| constructor; [exact WCH| exact S2]]|].
  split; [exact (alloc_cap_step PRIM_CAP_A MokRoomA.ALLOC_CAP_A CNT_CAP_A st st' X caps_ok_A HK S1 S2 S3 HO HPX S5 CV1)|].
  split.
  { (* a_nsec counts the live and the queued secondaries: at most |X| + 4177 *)
    destruct Hcap as (_ & A2 & _). rewrite app_nil_r in A2. unfold achunks in A2. rewrite nsecs_app in A2.
    pose proof S2 as W. unfold achunks in W. apply Forall_app in W as [_ WQ].
    destruct (qmem_state st 1 Hq S1 WQ) as [_ QS].
    pose proof (nsecs_le_len (map snd (map_to_list (a_live st)))) as NL. rewrite length_map in NL.
    assert (LX : (length (map_to_list (a_live st)) <= length X)%nat).
    { rewrite <- (length_map fst (map_to_list (a_live st))), <- (length_map fst X).
      apply List.NoDup_incl_length; [apply NoDup_ListNoDup; apply NoDup_fst_map_to_list|].
      intros k Hk. apply in_map_iff in Hk as ([k' v] & Ek & Hk). cbn [fst] in Ek. subst k'.
      apply in_map_iff. exists (k, chunk_size v). split; [reflexivity|]. apply HO.
      apply elem_of_map_to_list. apply list_elem_of_In. exact Hk. }
    assert (QQ : nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= 4177) by (unfold Q_CACHE, Q_MAX in QS; lia).
    assert (NS : a_nsec st + K_CHUNKS_BLOCK <= CNT_CAP_A + QSEC + K_CHUNKS_BLOCK) by (unfold QSEC; lia).
    eapply Z.le_trans; [exact NR1|]. apply Z.max_lub; [exact S4| exact NS]. }
  split; [change (prim_sizesA ((a_next st, n) :: X)) with (prim_bytes n + prim_sizesA X); lia|].
  split; [eapply Permutation_Forall; [apply Permutation_sym; exact PA| constructor; [exact MCH| exact S6]]|].
  change (MokReqA.lsecA ((a_next st, n) :: X)) with (MokReqA.lsec1 n + MokReqA.lsecA X). lia.
Qed.

(** free: the block leaves X; the result facts are afree_xpost's (AsanQTot.afree_total_x's post) *)
Lemma ownx_pop : forall X st st' p n,
  akeep st -> OWNX ((p, n) :: X) st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) ((p, n) :: X)) ->
  (forall q m, In (q, m) ((p, n) :: X) -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  Forall (fun b => snd b <= Q_MAX) ((p, n) :: X) ->
  incl (achunks st') (achunks st) -> a_qloc st' = a_qloc (afree_qs st p) -> a_qglob st' = a_qglob (afree_qs st p) ->
  (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c)) -> a_nres st' = a_nres st ->
  OWNX X st'.
Proof.
  intros X st st' p n HK (S1 & S2 & S3 & S4 & S5 & S6 & S7) HO HI HQ Hinc QL QG CV NR.
  assert (HPX : forall x, In x ((p, n) :: X) -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (HI q m Hx) as (chq & Lq & Sq). apply prim_bytes_le_any.
    destruct (live_wf _ _ _ S2 Lq) as (Wq & _). lia. }
  assert (Hn : 1 <= n <= Q_MAX).
  { destruct (HI p n (or_introl eq_refl)) as (chq & Lq & Sq). destruct (live_wf _ _ _ S2 Lq) as (Wq & _).
    inversion HQ as [|x l Hx _]; subst. cbn [snd] in Hx. lia. }
  pose proof (HPX (p, n) (or_introl eq_refl)) as Pn. cbn [snd] in Pn.
  pose proof (MokReqA.lsec1_le n ltac:(unfold Q_MAX in Hn; lia)) as Ln.
  split; [exact (qshape_queues (afree_qs st p) st' QL QG (qshape_afree_qs st p S1))|].
  split; [exact (Forall_incl_A _ _ _ S2 Hinc)|].
  split; [exact (alloc_cap_step PRIM_CAP_A MokRoomA.ALLOC_CAP_A CNT_CAP_A st st' ((p, n) :: X) caps_ok_A HK S1 S2 S3
                   HO HPX S5 CV)|].
  split; [rewrite NR; exact S4|].
  split; [change (prim_sizesA ((p, n) :: X)) with (prim_bytes n + prim_sizesA X) in S5; lia|].
  split; [exact (Forall_incl_A _ _ _ S6 Hinc)|].
  change (MokReqA.lsecA ((p, n) :: X)) with (MokReqA.lsec1 n + MokReqA.lsecA X) in S7. lia.
Qed.

(** the start: nothing owned, nothing carved *)
Lemma ownx_init : forall sb pa, OWNX [] (ainit sb pa).
Proof.
  intros sb pa. unfold OWNX.
  split; [unfold qshape; cbn [ainit a_qloc a_qglob app]; constructor|].
  split; [unfold achunks; cbn [ainit a_live a_qloc a_qglob]; rewrite map_to_list_empty; cbn; constructor|].
  split; [intros c Hc; unfold get_cls; cbn [ainit a_cls]; rewrite lookup_empty; cbn; unfold MokRoomA.ALLOC_CAP_A,
          UWIN, K_USER_MAP; lia|].
  split; [cbn [ainit a_nres]; unfold CNT_CAP_A, QSEC, K_CHUNKS_BLOCK; lia|].
  split; [cbn; unfold PRIM_CAP_A; lia|].
  split; [unfold secms, achunks; cbn [ainit a_live a_qloc a_qglob]; rewrite map_to_list_empty; cbn; constructor|].
  cbn. unfold MokReqA.SEC_LIVE. lia.
Qed.

(* ================================================================================================================= *)
(** ** The room ties at OWNX: what HPRE / HFPRE read *)
(* ================================================================================================================= *)
(** the class a request carves from holds at most H_A chunks: acap's exact count under alloc_capA *)
Lemma held_le_H : forall st c, akeep st -> alloc_capA MokRoomA.ALLOC_CAP_A st -> 1 <= c <= 31 ->
  held st [] 0 c <= MokRoomA.H_A c.
Proof.
  intros st c (Hao & Hwf & Hq & Hcap & Hfr) HA Hc.
  destruct Hwf as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (F1 & F2 & F3 & F4 & F5 & F6).
  destruct Hcap as (_ & _ & _ & A4). destruct (A4 c Hc) as (C1 & _ & _).
  destruct (HA c Hc) as (H1 & _). pose proof (size_of_class_ge32 c Hc) as S32.
  assert (Hh : 0 <= held st [] 0 c) by (unfold held, nprim, nbat; destruct (c =? K_BATCH_CLASS); lia).
  unfold MokRoomA.H_A. apply Z.div_le_lower_bound; [lia|].
  set (nf := c_num_freed (get_cls st c)) in *. set (cn := c_count (get_cls st c)) in *.
  set (hd := held st [] 0 c) in *. set (sz := size_of_class c) in *.
  assert (sz * hd <= (nf + cn + hd) * sz) by (rewrite (Z.mul_comm sz hd); apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

(** the pointer array's one possible commit fits PTR_MAX_A, and the large malloc's sec_room *)
Lemma ptr_ok : forall X st, OWNX X st -> 8 * (a_nres st + K_CHUNKS_BLOCK) <= MokRoomA.PTR_MAX_A.
Proof.
  intros X st (_ & _ & _ & S4 & _). pose proof caps_ok_A as (_ & _ & _ & _ & K4).
  unfold MokRoomA.PTR_MAX_A. lia.
Qed.

Lemma sec_room_ok : forall X st, akeep st -> OWNX X st -> sec_room st.
Proof.
  intros X st (_ & (W1 & _) & _) HO. pose proof (ptr_ok X st HO) as P. unfold sec_room, MokRoomA.PTR_MAX_A in *. lia.
Qed.

(** a large request's map is within RMAP_MAX_A *)
Lemma rmap_ok : forall n, 0 <= n <= MokReqA.RQ_MAX -> is_primary n = false -> sec_map_size n <= MokRoomA.RMAP_MAX_A.
Proof.
  intros n Hn Hp. pose proof (MokReqA.sec_big_A n ltac:(lia) Hp) as B.
  pose proof (sec_map_size_bounds n ltac:(unfold MokReqA.RQ_MAX in Hn; lia)) as S.
  unfold MokRoomA.RMAP_MAX_A. lia.
Qed.

(** sec_total counts each held large chunk's map *)
Definition secb (ch : achunk) : Z := match ch with CSec _ ms _ => ms | CPrim _ _ => 0 end.
Definition secsum (l : list achunk) : Z := fold_right (fun ch acc => secb ch + acc) 0 l.

Lemma fsum_app : forall l1 l2 : list Z, fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2.
Proof. induction l1 as [|x l1 IH]; intros l2; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma secsum_app : forall l1 l2, secsum (l1 ++ l2) = secsum l1 + secsum l2.
Proof. induction l1 as [|x l1 IH]; intros l2; unfold secsum in *; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma sec_total_secsum : forall st, MokInvA.sec_total st = secsum (achunks st).
Proof.
  intros st. unfold MokInvA.sec_total, MokInvA.sec_totalx, MokInvA.secs, asec_ranges. rewrite app_nil_r.
  induction (achunks st) as [|ch l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, fsum_app, IH.
  unfold secsum. cbn [fold_right]. destruct ch as [c m|mb ms m]; cbn [sec_iv map fold_right fst snd secb]; lia.
Qed.

(** the live chunks' maps are X's large map bytes *)
Lemma secsum_live : forall X st,
  Forall achunk_wf (achunks st) -> secms st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  List.NoDup (map fst X) ->
  secsum (map snd (map_to_list (a_live st))) = MokReqA.lsecA X.
Proof.
  intros X st HW HS HO HI ND.
  unfold achunks, secms in *. apply Forall_app in HW as [HW _]. apply Forall_app in HS as [HS _].
  set (L := map_to_list (a_live st)) in *.
  assert (E1 : secsum (map snd L) = MokReqA.zsumf MokReqA.lsec1 (map (fun qc : aptr * achunk => (fst qc, chunk_size (snd qc))) L)).
  { clear -HW HS. induction L as [|[q ch] L IH]; [reflexivity|].
    cbn [map] in HW, HS |- *. apply Forall_cons_iff in HW as [Hw HW]. apply Forall_cons_iff in HS as [Hs HS].
    unfold secsum, MokReqA.zsumf in *. cbn [fold_right snd fst] in *. rewrite (IH HW HS).
    assert (secb ch = MokReqA.lsec1 (chunk_size ch)); [|lia].
    destruct ch as [c m|mb ms m]; destruct Hw as (W1 & W2); cbn [secb chunk_size] in *; unfold MokReqA.lsec1.
    - destruct W2 as (W2 & _). rewrite W2. reflexivity.
    - rewrite large_not_primary by lia. exact Hs. }
  assert (P : Permutation (map (fun qc : aptr * achunk => (fst qc, chunk_size (snd qc))) L) X).
  { apply Stdlib.Sorting.Permutation.NoDup_Permutation.
    - apply (NoDup_map_inv fst). rewrite map_map. cbn [fst]. apply NoDup_ListNoDup. apply NoDup_fst_map_to_list.
    - exact (NoDup_map_inv fst X ND).
    - intros [q m]. split.
      + intros Hx. apply in_map_iff in Hx as ([q' ch] & Eg & Hx). cbn [fst snd] in Eg.
        injection Eg as <- <-. apply HO. apply elem_of_map_to_list. apply list_elem_of_In. exact Hx.
      + intros Hx. destruct (HI q m Hx) as (ch & Lq & Sq). apply in_map_iff. exists (q, ch).
        split; [cbn [fst snd]; rewrite Sq; reflexivity|].
        apply list_elem_of_In. apply elem_of_map_to_list. exact Lq. }
  rewrite E1. change (MokReqA.lsecA X) with (MokReqA.zsumf MokReqA.lsec1 X). apply MokReqA.zsumf_perm. exact P.
Qed.

Lemma bsum_nonneg_wf : forall l, Forall achunk_wf l -> 0 <= bsum l.
Proof.
  induction l as [|ch l IH]; intros HW; [unfold bsum; cbn; lia|].
  apply Forall_cons_iff in HW as [(W1 & _) HW]. rewrite bsum_cons. specialize (IH HW). lia.
Qed.

(** the queued chunks' maps: each within 12296 of its chunk, their bytes within the batches' *)
Lemma secsum_q : forall l, Forall achunk_wf l ->
  Forall (fun ch => match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end) l ->
  bsum l <= 2 ^ 40 -> secsum l <= bsum l + 12296 * nsecs l.
Proof.
  induction l as [|ch l IH]; intros HW HS HB; [unfold secsum, bsum, nsecs; cbn; lia|].
  apply Forall_cons_iff in HW as [Hw HW]. apply Forall_cons_iff in HS as [Hs HS].
  pose proof (bsum_nonneg_wf l HW) as B0. rewrite bsum_cons in HB. pose proof (proj1 Hw) as Hw1.
  specialize (IH HW HS ltac:(lia)). unfold secsum in *. cbn [fold_right]. rewrite nsecs_cons, bsum_cons.
  destruct ch as [c m|mb ms m]; destruct Hw as (W1 & W2); cbn [secb csec chunk_size] in *; [lia|].
  subst ms. pose proof (sec_map_size_bounds m ltac:(lia)). lia.
Qed.

Lemma bsum_batches : forall bs, Forall bshape bs -> bsum (flat_map b_chunks bs) <= batches_bytes bs.
Proof.
  induction bs as [|b bs IH]; intros HS; [unfold bsum; cbn; lia|].
  apply Forall_cons_iff in HS as [(S1 & _) HS]. cbn [flat_map]. rewrite bsum_app, bb_cons, S1.
  specialize (IH HS). unfold Q_BATCH_BYTES. lia.
Qed.

(** the bound HPRE / HFPRE give MokInvA r11's sec_total premise from *)
Definition QSEC_BYTES : Z := Q_CACHE + Q_MAX + 12296 * 4177.

Lemma sec_total_le : forall X st, akeep st -> OWNX X st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  List.NoDup (map fst X) -> MokInvA.sec_total st <= MokReqA.lsecA X + QSEC_BYTES.
Proof.
  intros X st HK OX HO HI ND. pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  rewrite sec_total_secsum. unfold achunks. rewrite secsum_app.
  rewrite (secsum_live X st S2 S6 HO HI ND).
  pose proof S2 as W. unfold achunks in W. apply Forall_app in W as [_ WQ].
  pose proof S6 as SQ. unfold secms, achunks in SQ. apply Forall_app in SQ as [_ SQ].
  destruct (qmem_state st 1 Hq S1 WQ) as [_ QS].
  pose proof (bsum_batches _ S1) as BB.
  destruct Hq as (Q1 & Q2 & _ & Q4 & Q5). rewrite bb_app in BB.
  assert (BQ : bsum (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= Q_CACHE + Q_MAX) by lia.
  pose proof (secsum_q _ WQ SQ ltac:(unfold Q_CACHE, Q_MAX in BQ; lia)) as SS.
  assert (NQ : nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= 4177) by (unfold Q_CACHE, Q_MAX in QS; lia).
  unfold QSEC_BYTES. lia.
Qed.

(** OWNX reads X only through its two sums, so a permutation of X keeps it (OWNA_A_perm's new part) *)
Lemma ownx_perm : forall X Y st, Permutation X Y -> OWNX X st -> OWNX Y st.
Proof.
  intros X Y st HP (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  change (prim_sizesA X) with (MokReqA.zsumf prim_bytes X) in S5.
  change (MokReqA.lsecA X) with (MokReqA.zsumf MokReqA.lsec1 X) in S7.
  rewrite (MokReqA.zsumf_perm prim_bytes _ _ HP) in S5. rewrite (MokReqA.zsumf_perm MokReqA.lsec1 _ _ HP) in S7.
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
  split; [exact S6| exact S7].
Qed.
