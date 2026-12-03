(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2B.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2B.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2B
   = the r2 port of         D17b/AsanW/ARecW2B.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(*            (W2, Quarantine::Recycle;          ): the quarantine after W2 + W4, the memory half of AQUAR at
   recycle_st: its constants, the mutex (both bytes free), the thread's cache, the global cache (the staying batches)
   and the init flag, framed across Recycle's writes (wmono) and then DoRecycle's recy_W (munch only); with
   ARecW2A's qcoupled_rec and qnum_after. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AQConst ARep ARepQ ARepQP AHeapP ASec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ARepFrame AFrameD AKit ARecycleS ADorecD F_adorec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2Q ARecW2G ARecW2H ARecW2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** ** munch-only frames *)
Lemma stk_munchQ : forall W m m' lo hi, stk asegs m lo hi -> munch W m m' -> disjoint_from W lo (hi - lo) -> stk asegs m' lo hi.
Proof.
  intros W m m' lo hi (H0 & H1 & H) MU D. split; [lia|]. split; [lia|]. intros a Ha.
  assert (E : m' (wa a) = m (wa a)) by (apply MU; rewrite wa_unsigned by lia; eapply disjoint_outside; [exact D| lia]).
  destruct (H a Ha) as [Hw (b & Hb)]. split; [rewrite (wview_agree asegs m m' _ E); exact Hw|].
  exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

Lemma aintal_munch : forall W m m' ia, aintal ia m -> munch W m m' ->
  disjoint_from W AIA_FLAG 4 -> disjoint_from W AIA_BASE AIA_SIZE -> aintal ia m'.
Proof.
  intros W m m' ia (F & S & Z0) MU DF DB. split; [| split].
  - eapply cells_munchD; [exact F | exact MU | exact DF].
  - eapply stk_munchQ; [exact S | exact MU |]. replace (AIA_BASE + AIA_SIZE - AIA_BASE) with AIA_SIZE by lia. exact DB.
  - intros Hia j Hj. eapply bytes_at_agree; [exact (Z0 Hia j Hj)|].
    intros i Hi. apply MU. rewrite length_le8 in Hi. unfold AIA_MAP1, AIA_MAP1_LEN, AIA_BASE, AIA_SIZE in *. cbn in Hj.
    rewrite wa_unsigned by lia. eapply disjoint_outside; [exact DB| lia].
Qed.

Lemma aqcache_munch : forall L W m m' C bs qs bytes, aqcache L m C bs qs bytes -> munch W m m' -> disjoint_from W C 32 ->
  Forall (fun q => disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs -> aqcache L m' C bs qs bytes.
Proof.
  intros L W m m' C bs qs bytes (QC & AB) MU D DB. split.
  - eapply cells_munchD; [exact QC| exact MU| exact D].
  - eapply abatches_to_munch; [exact AB| exact MU| exact DB].
Qed.

(** the representation with its quarantine hole off, and the hole *)
Lemma arep_of_hq : forall H L st X m, AREP (hq_off H) L st X m -> ah_quar H L st X m -> AREP H L st X m.
Proof.
  intros H L st X m (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) HQ.
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj HQ (conj A7 (conj A8 (conj A9 (conj A10 (conj A11 A12))))))))))).
Qed.

(** ** AQUAR at the recycled state *)
Lemma aquar_after : forall L st X Qc (D Rr : list (abatch * qbatchc)) b2 X2 st2 (m mm m2 : amem) (sp sp0 : word) T,
  alayout_ok L -> awf L st X -> 0 <= a_nres st <= 1048576 ->
  AQUARr_at L st X Qc m ->
  length (a_qglob st) = length (q_glob Qc) ->
  Permutation (qslots (D ++ Rr)) (qslots (combine (a_qglob st) (q_glob Qc))) ->
  Permutation (qents (D ++ Rr)) (qents (combine (a_qglob st) (q_glob Qc))) ->
  Forall qok (D ++ Rr) ->
  b2 = batches_bytes (map fst Rr) -> b2 <= Q_MIN ->
  ATOP <= bv_unsigned sp - REC_STK ->
  munch ((bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
         :: qrange L (combine (a_qglob st) (q_glob Qc))) m mm -> wmono asegs m mm ->
  rw_cells asegs mm AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  aqcache L mm AQ_GCACHE (map fst Rr) (map snd Rr) b2 ->
  ATOP <= T -> ATOP <= bv_unsigned sp0 - DORC_STK ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus (set_qglob (map fst Rr) b2 st) (map fst D))) ->
  munch ((T, T + 32) :: recy_W L (set_qglob (map fst Rr) b2 st) (map fst D) (map snd D) sp0 DORC_STK) mm m2 ->
  xrec X (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D)) X2 ->
  st2 = AsanCtrlSt.do_recycle_st (set_qglob (map fst Rr) b2 st) (map fst D) ->
  AQUAR L st2 X2 m2.
Proof.
  intros L st X Qc D Rr b2 X2 st2 m mm m2 sp sp0 T ALO AWF NR AQ LEN PS PE OKL EB2 B2 SPA MUr WMr MXr AGr TA SPB
    SWFQ MU2 XR2 EST2.
  pose proof atop_range as ATR.
  pose proof AQ as ((GMX & GMU) & TC & GC & IA & QCP & QN).
  pose proof QCP as (LQ & LG & QOK & QND & QNDS & QBB & QBQ & QSP). cbv zeta in QBB, QNDS.
  set (st1 := set_qglob (map fst Rr) b2 st) in *.
  destruct (do_recycle_st_q (map fst D) st1) as (E1 & E2 & E3 & E4). rewrite <- EST2 in E1, E2, E3, E4.
  pose proof (ao_t _ ALO) as (OT0 & OT1 & OT2 & OTs & OTi). unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in OTs, OTi.
  pose proof (ad_t_res _ ALO) as DTR. unfold adisj in DTR.
  (* every batch slot of the quarantine *)
  assert (QBA : Forall (bslot_busy X) (q_loc Qc ++ q_glob Qc)).
  { apply Forall_forall. intros q IN. unfold bslot_busy. apply QBB. apply in_map. exact IN. }
  pose proof (batch_slots_ok L st X _ AWF QBA) as QSA. apply Forall_app in QSA. destruct QSA as (QSL & QSG).
  rewrite map_app in QNDS.
  (* the recycled batches *)
  pose proof (rbatches_ok_of X D Rr (a_qglob st) (q_glob Qc) _ LEN PS PE QOK
                (NoDup_app_remove_l _ _ QNDS) ltac:(rewrite map_app, Forall_app in QSP; apply Forall_map; exact (proj2 QSP))
                (proj2 (proj1 (Forall_app _ _ _) QBA))) as RBD.
  pose proof RBD as (QOKD & _ & _ & _).
  pose proof (slots_incl st (q_glob Qc) D Rr LEN PS) as SIN.
  assert (QSKD : Forall (bslot_ok st) (map snd D)).
  { rewrite Forall_forall in QSG |- *. intros q IN. assert (I2 : In (qb_slot q) (map qb_slot (q_glob Qc))) by (apply SIN; apply in_map; exact IN).
    apply in_map_iff in I2. destruct I2 as (q' & E & INq'). destruct (QSG q' INq') as (Q0 & Q1 & Q2).
    unfold bslot_ok. rewrite <- E. split; [exact Q0| split; assumption]. }
  pose proof (keys_incl st (q_glob Qc) D Rr LEN PE) as KIN.
  (* a quarantine batch slot is no recycled chunk's slot *)
  assert (NKK : forall k, In k (map qb_slot (q_loc Qc) ++ map qb_slot (q_glob Qc)) ->
                  ~ In (K_BATCH_CLASS, k) (qprim_ids (qentries (map fst D) (map snd D)))).
  { intros k IS IK. apply KIN in IK.
    destruct (proj1 (QBQ K_BATCH_CLASS k) ltac:(apply in_or_app; left; rewrite qprim_ids_app; apply in_or_app; right; exact IK))
      as (b1 & B1 & B2' & B3 & B4).
    destruct (proj1 (QBB k) ltac:(rewrite map_app; exact IS)) as (b2' & C1 & C2 & C3 & C4).
    assert (EB : b1 = b2') by (eapply busy_unique; [exact AWF| exact B1| exact C1| congruence| congruence]).
    subst b2'. congruence. }
  (* the staying slots (local, and the global ones that stay) are not recycled *)
  assert (NDDR : List.NoDup (qslots D ++ qslots Rr)).
  { rewrite <- qslots_app. eapply Permutation_NoDup; [apply Permutation_sym; exact PS|].
    rewrite qslots_combine by exact LEN. exact (NoDup_app_remove_l _ _ QNDS). }
  assert (NKL : forall k, In k (map qb_slot (q_loc Qc)) -> ~ In k (map qb_slot (map snd D))).
  { intros k IL ID. apply SIN in ID. exact (nodup_app_disjQ _ _ _ QNDS IL ID). }
  assert (NKR : forall k, In k (map qb_slot (map snd Rr)) -> ~ In k (map qb_slot (map snd D))).
  { intros k IR ID. rewrite map_map in IR, ID. exact (nodup_app_disjQ _ _ _ NDDR ID IR). }
  (* DoRecycle's footprint, apart from what stays *)
  assert (DB2 : forall q, bslot_ok st q -> ~ In (qb_slot q) (map qb_slot (map snd D)) ->
                  ~ In (K_BATCH_CLASS, qb_slot q) (qprim_ids (qentries (map fst D) (map snd D))) ->
                  disjoint_from ((T, T + 32) :: recy_W L st1 (map fst D) (map snd D) sp0 DORC_STK)
                                (abatch_addr L (qb_slot q)) Q_BATCH_BYTES).
  { intros q Hq NK NK2. destruct (batch_bounds L st q ALO Hq) as (_ & _ & _ & BB4 & _). cbn [disjoint_from].
    split; [unfold Q_BATCH_BYTES; lia|]. destruct Hq as (Q0 & Q1 & Q2).
    eapply recy_W_batch; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOKD| exact QSKD| exact SPB| exact Q0| exact Q1
                         | exact Q2| exact NK| exact NK2]. }
  assert (DI2 : forall A n, AIMG_LO <= A -> A + n <= AIMG_HI -> AINSTANCE + 728 <= A -> 0 <= n ->
                  disjoint_from ((T, T + 32) :: recy_W L st1 (map fst D) (map snd D) sp0 DORC_STK) A n).
  { intros A n HA1 HA2 HA3 HN. cbn [disjoint_from]. split; [unfold AIMG_HI in *; lia|].
    eapply recy_W_apart; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOKD| | exact SPB| exact HN| left; split; [| split]; lia].
    eapply Forall_impl; [| exact QSKD]. intros q Hq. destruct (batch_bounds L st q ALO Hq) as (_ & _ & BB3 & BB4 & _).
    unfold Q_BATCH_BYTES. lia. }
  (* Recycle's footprint, apart from what stays *)
  assert (DQ1 : forall A n, (forall q, In q (q_glob Qc) -> A + n <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= A) ->
                  A + n <= bv_unsigned sp - REC_STK -> (A + n <= AQ_MUTEX \/ AQ_MUTEX + 4 <= A) -> (A + n <= AQ_GCACHE \/ AQ_GCACHE + 32 <= A) ->
                  disjoint_from ((bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
                                 :: qrange L (combine (a_qglob st) (q_glob Qc))) A n).
  { intros A n HQ H1 H2 H3. cbn [disjoint_from]. split; [lia|]. split; [exact H2|]. split; [exact H3|].
    apply ARepQP.disjoint_from_Forall. apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN.
    destruct IN as ([b q] & <- & INp). pose proof (in_combine_r _ _ _ _ INp) as INq. unfold qa, Q_BATCH_BYTES. cbn [fst snd].
    destruct (HQ q INq) as [Hq|Hq]; lia. }
  assert (GHI : forall q, In q (q_glob Qc) -> AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= ATOP
                  /\ al_res L <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104).
  { intros q IN. rewrite Forall_forall in QSG. destruct (batch_bounds L st q ALO (QSG q IN)) as (B1 & B2' & B3 & B4 & _).
    lia. }
  exists (mkQConc (q_loc Qc) (map snd Rr) (q_ia Qc) (q_pend Qc)).
  unfold AQUAR_at. cbn [q_loc q_glob q_ia q_pend]. rewrite E1, E2, E3, E4. cbn [st1 set_qglob a_qloc a_qloc_bytes a_qglob a_qglob_bytes].
  split; [| split; [| split; [| split; [| split]]]].
  - (* the constants and the mutex *)
    split.
    + eapply cells_munchD; [| exact MU2| cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                                         apply DI2; unfold AQ_MAX, AIMG_LO, AIMG_HI, AINSTANCE; lia].
      eapply cells_frame; [exact GMX| exact MUr| exact WMr|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      apply DQ1; [intros q IN; destruct (GHI q IN) as (G1 & _); unfold AQ_MAX, AIMG_HI in *; lia
                 | unfold AQ_MAX, AIMG_HI in *; lia| unfold AQ_MAX, AQ_MUTEX; lia| unfold AQ_MAX, AQ_GCACHE; lia].
    + eapply cells_munchD; [exact MXr| exact MU2| cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                                         apply DI2; unfold AQ_MUTEX, AIMG_LO, AIMG_HI, AINSTANCE; lia].
  - (* the thread's cache *)
    eapply aqcache_munch.
    + eapply aqcache_frame; [exact MUr| exact WMr| exact TC| |].
      * unfold aq_tcache. apply DQ1; [intros q IN; destruct (GHI q IN) as (_ & _ & G3 & G4); lia| lia
                                    | unfold AQ_MUTEX; lia| unfold AQ_GCACHE; lia].
      * intros q INq. rewrite Forall_forall in QSL. destruct (batch_bounds L st q ALO (QSL q INq)) as (_ & _ & B3 & B4 & _).
        apply DQ1; [| unfold Q_BATCH_BYTES; lia| unfold AQ_MUTEX, AIMG_HI, Q_BATCH_BYTES in *; lia
                   | unfold AQ_GCACHE, AIMG_HI, Q_BATCH_BYTES in *; lia].
        intros q' INq'. assert (NE : qb_slot q <> qb_slot q').
        { intros E. apply (nodup_app_disjQ _ _ (qb_slot q) QNDS); [apply in_map; exact INq|]. rewrite E. apply in_map. exact INq'. }
        assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
        unfold abatch_addr, aslot_addr. rewrite S24. unfold Q_BATCH_BYTES. nia.
    + exact MU2.
    + cbn [disjoint_from]. unfold aq_tcache. split; [lia|].
      eapply recy_W_tcache; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOKD| exact QSKD| exact SPB| lia| lia| lia].
    + rewrite Forall_forall in QSL |- *. intros q INq. apply DB2; [exact (QSL q INq)| apply NKL; apply in_map; exact INq|].
      apply NKK. apply in_or_app. left. apply in_map. exact INq.
  - (* the global cache: the staying batches *)
    eapply aqcache_munch; [exact AGr| exact MU2| apply DI2; unfold AQ_GCACHE, AIMG_LO, AIMG_HI, AINSTANCE; lia|].
    rewrite Forall_forall. intros q INq.
    assert (IG : In (qb_slot q) (map qb_slot (q_glob Qc))).
    { rewrite <- (qslots_combine (a_qglob st) (q_glob Qc) LEN). eapply Permutation_in; [exact PS|].
      rewrite qslots_app. apply in_or_app. right. unfold qslots. rewrite <- map_map. apply in_map. exact INq. }
    assert (OKq : bslot_ok st q).
    { apply in_map_iff in IG. destruct IG as (q' & E & INq'). rewrite Forall_forall in QSG. destruct (QSG q' INq') as (Q0 & Q1 & Q2).
      unfold bslot_ok. rewrite <- E. split; [exact Q0| split; assumption]. }
    apply DB2; [exact OKq| apply NKR; apply in_map; exact INq|]. apply NKK. apply in_or_app. right. exact IG.
  - (* the init flag *)
    eapply aintal_munch; [| exact MU2| apply DI2; unfold AIA_FLAG, AIMG_LO, AIMG_HI, AINSTANCE; lia
                          | apply DI2; unfold AIA_BASE, AIA_SIZE, AIMG_LO, AIMG_HI, AINSTANCE; lia].
    eapply aintal_frame; [exact MUr| exact WMr| exact IA| |].
    + apply DQ1; [intros q IN; destruct (GHI q IN) as (G1 & _); unfold AIA_FLAG, AIMG_HI in *; lia
                 | unfold AIA_FLAG, AIMG_HI in *; lia| unfold AIA_FLAG, AQ_MUTEX; lia| unfold AIA_FLAG, AQ_GCACHE; lia].
    + apply DQ1; [intros q IN; destruct (GHI q IN) as (G1 & _); unfold AIA_BASE, AIA_SIZE, AIMG_HI in *; lia
                 | unfold AIA_BASE, AIA_SIZE, AIMG_HI in *; lia| unfold AIA_BASE, AIA_SIZE, AQ_MUTEX; lia
                 | unfold AIA_BASE, AIA_SIZE, AQ_GCACHE; lia].
  - (* coupled: the recycled keys out *)
    assert (QC2 : qcoupled L st2 X2 (mkQConc (q_loc Qc) (map snd Rr) (q_ia Qc) (q_pend Qc))).
    { eapply qcoupled_rec; [exact AWF| exact QCP| exact LEN| exact PS| exact PE| | | exact XR2].
      - rewrite E1. reflexivity.
      - rewrite E3. reflexivity. }
    exact QC2.
  - (* the bytes *)
    eapply qnum_after; [exact QN| | | | | exact EB2| exact B2|].
    + rewrite E1. reflexivity.
    + rewrite E2. reflexivity.
    + rewrite E3. reflexivity.
    + rewrite E4. reflexivity.
    + apply Forall_map. apply Forall_app in OKL. eapply Forall_impl; [| exact (proj2 OKL)]. intros p (_ & HP & _). exact HP.
Qed.

End CANSEC1.
