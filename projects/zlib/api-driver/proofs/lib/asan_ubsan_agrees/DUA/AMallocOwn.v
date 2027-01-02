(*                (J3 (c),           ): DUA/OwnA.amallocD_STOT_stmt (OwnA r4,          's j3r4), on          NEW.
   - [amalloc_STOT_x]:          's AMallocT.amalloc_STOT with        's amalloc_post (amalloc_keeps_x on the primary
     path, amalloc_k_x past the large path's anonymous map), the ledger invariant (AKLw) and the frame (AFreeOwn.AKLf).
   - [amallocD_STOT]: (c) at OWN_A. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AEvents AKl AMallocT AFreeK AFreeKE AFreeKT OwnA
  AFreeOwn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(** AEvents.amalloc_ev with its class premise at the request's class only *)
Lemma amalloc_ev1 : forall ATOP RESV st n,
  0 <= n -> 0 <= a_space_beg st -> 0 <= a_ptr_array st + 8 * a_nres st ->
  (is_primary n = true -> 0 <= c_mapped_user (get_cls st (class_id (needed_size n)))
                          /\ 0 <= c_mapped_free_array (get_cls st (class_id (needed_size n)))) ->
  tevents EV_A (amalloc ATOP RESV st n).
Proof.
  intros ATOP RESV st n Hn Hs Hp Hc. unfold amalloc. cbv zeta.
  if_eqn E0; [exact I|]. apply Bool.orb_false_iff in E0 as [_ E0]. apply Z.ltb_ge in E0.
  destruct (is_primary n) eqn:Hpr.
  - pose proof (primary_class_facts n Hn Hpr) as F. cbv zeta in F. destruct F as ([F1 _] & _).
    destruct (Hc eq_refl) as [Hu Hf].
    apply cache_alloc_ev; [unfold region_beg, K_REGION; lia| exact Hu| exact Hf|].
    intros st' b. destruct b; [|exact I]. te_crush te_ret.
  - assert (Hns : 65536 < needed_size n).
    { unfold needed_size. rewrite Hpr. unfold is_primary, K_MAX_SIZE in Hpr. apply Z.leb_gt in Hpr.
      pose proof (rz_size_nonneg n). lia. }
    pose proof (rup_ge (needed_size n) PG ltac:(unfold PG; lia)). pose proof (rup_le (needed_size n) PG ltac:(unfold PG; lia)).
    apply large_alloc_ev; [unfold sec_map_size, PG in *; lia| exact Hp|].
    intros st' [ch|]; [|exact I]. te_crush te_ret.
Qed.

Lemma tev_gev : forall {rc : runConstT} AV EV {R} (t : AM R), tevents EV t -> gevents AV EV t.
Proof.
  intros rc AV EV R t. induction t as [r|e k IH]; cbn [tevents gevents]; [auto|].
  intros [He Hk]. split; [exact He|]. intros z _. apply IH. apply Hk.
Qed.

(** the secondary ranges after malloc's new live entry: its own, then those there *)
Lemma achunks_insert : forall st st' k ch, (a_live st) !! k = None -> a_live st' = <[k := ch]> (a_live st) ->
  a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st -> Permutation (achunks st') (ch :: achunks st).
Proof.
  intros st st' k ch FR L Q G. unfold achunks. rewrite L, Q, G.
  eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_map; apply map_to_list_insert; exact FR|].
  cbn [map snd app]. apply Permutation_refl.
Qed.

Lemma asec_insert_perm : forall st st' k ch, (a_live st) !! k = None -> a_live st' = <[k := ch]> (a_live st) ->
  a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st -> Permutation (asec_ranges st') (sec_iv ch ++ asec_ranges st).
Proof.
  intros st st' k ch FR L Q G. unfold asec_ranges. pose proof (achunks_insert st st' k ch FR L Q G) as P.
  apply (flat_map_perm sec_iv) in P. cbn [flat_map] in P. exact P.
Qed.

Lemma sec_big : forall n, 0 <= n -> is_primary n = false -> 64512 < n.
Proof.
  intros n Hn Hp. destruct (Z_lt_dec n 70000) as [L|L]; [|lia].
  rewrite is_primary_iff in Hp by lia. apply Z.leb_gt in Hp. exact Hp.
Qed.

Lemma nsecs_le_len : forall l, nsecs l <= Z.of_nat (length l).
Proof. induction l as [|x l IH]; [unfold nsecs; cbn; lia|]. rewrite nsecs_cons. cbn [length]. destruct (csec x); lia. Qed.

Lemma sec_map_size_pg : forall n, sec_map_size n mod PG = 0.
Proof.
  intros n. unfold sec_map_size, rup.
  replace ((needed_size n + PG - 1) / PG * PG + PG) with (((needed_size n + PG - 1) / PG + 1) * PG) by ring.
  apply Z.mod_mul. unfold PG. lia.
Qed.

Section AMallocOwnS. Context {rc : runConstT}.

Lemma aev_ok_A_f : forall AV AV' mo0 e, incl AV AV' -> EV_A e -> aev_ok AV (AKLf (AKLw AV') mo0) e.
Proof using .
  intros AV AV' mo0 e Hi He.
  assert (Hm : forall n dec, aev_tree ATOP e = enode n dec -> mem_node n).
  { intros n dec Hn. destruct e; cbn [EV_A] in He; try contradiction; cbn [aev_tree] in Hn.
    + apply enode_inj in Hn as [<- _]. first [exact I | (
        destruct He as (_ & _ & [(_ & ->)|(_ & ->)]); vm_compute; reflexivity)].
    + unfold enode in Hn. discriminate. }
  apply aev_ok_frame; [exact Hm|]. apply aev_ok_lift; [exact Hm|]. apply aev_ok_EV; [exact Hi| exact He].
Qed.

(** side 2's malloc tree: amalloc_post, the agreement with the ledger invariant for the new must-avoid list, the frame *)
Theorem amalloc_STOT_x : forall RESV st n s mo,
  akeep st -> 0 <= n <= 2^32 ->
  (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))) -> sec_room st ->
  AKLw (RESV ++ asec_ranges st) mo -> minv (ModelX.strip mo) -> m_halted mo = None ->
  tglob nstep PhiPA (amembed (amalloc ATOP RESV st n) s) mo ->
  STOTA (amembed (amalloc ATOP RESV st n) s) mo
        (fun r s' mo' => amalloc_post (RESV ++ asec_ranges st) ATOP st n r /\ s' = s
                         /\ AKLw (RESV ++ asec_ranges (fst r)) mo' /\ vm_only mo mo' /\ minv (ModelX.strip mo') /\ m_halted mo' = None).
Proof using .
  intros RESV st n s mo HK Hn Hprim Hsr HKL Hmi Hh HT.
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  set (AV := RESV ++ asec_ranges st) in *.
  assert (Hns : needed_size n <= 2^40).
  { unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
    pose proof (rz_log_range n) as Hrl. pose proof (rz_size_nonneg n).
    assert (rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
      apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia]. }
    destruct (is_primary n); lia. }
  assert (TE0 : tevents EV_A (amalloc ATOP RESV st n)).
  { apply amalloc_ev1; [lia| unfold addr_ok in Hao; lia| unfold addr_ok, sec_room in *; lia|].
    intros Hp. destruct (Hprim Hp) as (R1 & _ & _ & R4 & _). lia. }
  assert (HK0 : AKLf (AKLw AV) mo mo) by (split; [exact HKL| split; [apply vm_only_refl| split; [exact Hmi| exact Hh]]]).
  destruct (is_primary n) eqn:Hp.
  - pose proof (amalloc_keeps_x AV ATOP RESV st n HK Hn (fun _ => Hprim eq_refl) ltac:(intros E; rewrite Hp in E; discriminate E)) as GT.
    eapply STOT_mono.
    + exact (amembed_stot_g AV (AKLf (AKLw AV) mo) EV_A (fun e He => aev_ok_A_f AV AV mo e (incl_refl _) He)
               _ _ 3 s mo HK0 (tev_gev AV EV_A _ TE0) GT HT).
    + intros r s' mo' (HP & -> & (HK' & Hv' & Hmi' & Hh')). split; [exact HP|]. split; [reflexivity|].
      split; [|split; [exact Hv'| split; [exact Hmi'| exact Hh']]].
      eapply AKLw_incl; [|exact HK'].
      destruct HP as (_ & _ & _ & QL & _ & QG & _ & _ & _ & ch & LV & _ & HC & _).
      rewrite (HC Hp) in LV.
      intros iv Hiv. apply in_app_or in Hiv as [Hiv|Hiv]; [apply in_or_app; left; exact Hiv|].
      pose proof (asec_insert_incl st (a_next st) (CPrim (class_id (needed_size n)) n) (a_next st)) as INS.
      assert (E : asec_ranges (fst r) = asec_ranges (set_next (a_next st)
                    (set_live (<[a_next st := CPrim (class_id (needed_size n)) n]> (a_live st)) st))).
      { unfold asec_ranges, achunks. cbn [a_live a_qloc a_qglob set_next set_live]. rewrite LV, QL, QG. reflexivity. }
      rewrite E in Hiv. apply INS in Hiv. cbn [sec_iv app] in Hiv. apply in_or_app. right. exact Hiv.
  - destruct HKL as [HKc HKw].
    assert (Hms : 0 < sec_map_size n < 2^63).
    { assert (65536 < needed_size n).
      { unfold needed_size. rewrite Hp. unfold is_primary, K_MAX_SIZE in Hp. apply Z.leb_gt in Hp.
        pose proof (rz_size_nonneg n). lia. }
      pose proof (rup_ge (needed_size n) PG ltac:(unfold PG; lia)). pose proof (rup_le (needed_size n) PG ltac:(unfold PG; lia)).
      unfold sec_map_size, PG in *. lia. }
    rewrite (amalloc_large_eq ATOP RESV st n Hp ltac:(lia) Hns) in HT, TE0 |- *.
    cbn [tevents] in TE0. destruct TE0 as [_ TEk].
    cbn [amembed aev_tree] in HT |- *.
    pose proof HT as HT0. unfold ebind, enode in HT0. cbn [tglob ITree.bind] in HT0. destruct HT0 as [Hphi HTk].
    apply (STOT_ebind_enode _ _ _ mo (fun a mo' => good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a
             /\ AKLf (AKLw (AV ++ [(a, a + sec_map_size n)])) mo mo'
             /\ tglob nstep PhiPA (amembed (amalloc_k ATOP RESV st n a) s) mo')).
    + intros rsp mo' evs Hs.
      destruct (anon_step AV AV (sec_map_size n) mo rsp mo' evs (incl_refl _) Hms HKc (proj2 (proj2 (proj2 Hphi))) Hs)
        as (-> & a & Ha & Hg & HK').
      destruct (nstep_mm_vm_only (NMmap 0 (sec_map_size n) PROT_RW F_ANON) mo rsp mo' [] ltac:(reflexivity) Hs) as [Hv' _].
      destruct (minv_strip_vm_only mo mo' Hmi Hv') as [Hmi' Hh0].
      assert (Hh' : m_halted mo' = None) by (rewrite Hh0; exact Hh).
      pose proof (nstep_vm_wf (NMmap 0 (sec_map_size n) PROT_RW F_ANON) mo rsp mo' [] ltac:(first [exact I | (vm_compute; reflexivity)]) Hs HKw) as Hw'.   (* mem_node's NMmap arm *)
      split; [reflexivity|]. exists a. split; [exact Ha|]. split; [exact Hg|].
      split; [split; [split; [exact HK'| exact Hw']| split; [exact Hv'| split; [exact Hmi'| exact Hh']]]|].
      specialize (HTk _ _ _ Hs). rewrite Ha in HTk. cbn [ITree.bind] in HTk. exact HTk.
    + intros code mo' Hx. cbn in Hx. exact Hx.
    + destruct Hphi as (_ & _ & Hs & _). apply nstep_progress_mmap; [exact Hs| vm_compute; reflexivity].
    + intros a mo' (Hg & HK' & HT'). eapply STOT_mono.
      * exact (amembed_stot_g AV (AKLf (AKLw (AV ++ [(a, a + sec_map_size n)])) mo) EV_A
                 (fun e He => aev_ok_A_f AV (AV ++ [(a, a + sec_map_size n)]) mo e (incl_appl _ (incl_refl _)) He)
                 _ _ 2 s mo' HK' (tev_gev AV EV_A _ (TEk a)) (amalloc_k_x AV ATOP RESV st n a HK Hn Hp Hsr eq_refl Hg) HT').
      * intros r s' mo1 ((HP & LV) & -> & (HK1 & Hv1 & Hmi1 & Hh1)).
        split; [exact HP|]. split; [reflexivity|].
        split; [|split; [exact Hv1| split; [exact Hmi1| exact Hh1]]].
        eapply AKLw_incl; [|exact HK1].
        destruct HP as (_ & _ & _ & QL & _ & QG & _).
        pose proof (asec_insert_incl st (a_next st) (CSec a (sec_map_size n) n) (a_next st)) as INS.
        assert (E : asec_ranges (fst r) = asec_ranges (set_next (a_next st)
                      (set_live (<[a_next st := CSec a (sec_map_size n) n]> (a_live st)) st))).
        { unfold asec_ranges, achunks. cbn [a_live a_qloc a_qglob set_next set_live]. rewrite LV, QL, QG. reflexivity. }
        intros iv Hiv. apply in_app_or in Hiv as [Hiv|Hiv]; [apply in_or_app; left; apply in_or_app; left; exact Hiv|].
        rewrite E in Hiv. apply INS in Hiv. cbn [sec_iv app] in Hiv.
        destruct Hiv as [<-|Hiv]; [apply in_or_app; right; left; reflexivity|].
        apply in_or_app. left. apply in_or_app. right. exact Hiv.
Qed.

(** (c): malloc at OWN_A *)
Theorem amallocD_STOT : forall RESV PRIM_CAP ALLOC_CAP CNT_CAP, amallocD_STOT_stmt RESV PRIM_CAP ALLOC_CAP CNT_CAP.
Proof using .
  intros RESV PRIM_CAP ALLOC_CAP CNT_CAP X n s mo HC HO Hn HX HCNT HT.
  assert (N28 : 1 <= n <= 2^28) by (destruct Hn as [Hn1 Hn2]; unfold Q_MAX in Hn2; lia).
  destruct HO as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14).
  set (st := psa_m s) in *.
  pose proof O1 as (Hao & Hwf & Hq & Hcap & Hfr).
  assert (Hprim : is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))).
  { intros Hp. pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & _).
    apply (cls_room_of_cap PRIM_CAP ALLOC_CAP CNT_CAP st); [exact O1| exact O4| exact HC| lia]. }
  assert (Hsr : sec_room st).
  { destruct Hwf as (W1 & _). destruct HC as (_ & _ & _ & _ & K4). unfold sec_room, QSEC in *. lia. }
  assert (HPX : forall x, In x X -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (O11 q m Hx) as (chq & Lq & Sq). apply prim_bytes_nonneg.
    destruct (live_wf _ _ _ O3 Lq) as (Wq & _). lia. }
  unfold amallocD in HT |- *. unfold mbind at 1 in HT. unfold mbind at 1. unfold mget in HT |- *.
  cbn [ebind ITree.bind fst snd] in HT |- *.
  pose proof (tglob_ebind_l nstep PhiPA _ _ _ HT) as HTm.
  eapply STOT_bind; [exact (amalloc_STOT_x RESV st n s mo O1 ltac:(lia) Hprim Hsr O7 O9 O10 HTm)|].
  intros [st' r] s' mo' (HP & -> & KL1 & V1 & MI1 & H1).
  pose proof HP as (K1 & CV1 & NR1 & QL1 & QLB1 & QG1 & QGB1 & SR & NX & ch & LV & SZ & HCp & HCs).
  cbn [fst snd] in *. subst r.
  cbv beta iota. unfold mbind, mupd. cbn [ebind ITree.bind fst snd].
  eapply STOT_mono; [apply STOT_ret|]. intros a s2 mo2 (-> & -> & ->).
  exists (a_next st). split; [reflexivity|].
  destruct (vm_only_tables mo mo' V1) as [F1 F2].
  split; [|split; [reflexivity| split; [exact F1| exact F2]]].
  change (psa_m (set_ma st' s)) with st'.
  assert (FR : (a_live st) !! (a_next st) = None).
  { destruct ((a_live st) !! (a_next st)) eqn:E; [|reflexivity]. apply Hfr in E. lia. }
  assert (NIX : ~ In (a_next st) (map fst X)).
  { intros Hin. apply in_map_iff in Hin as ([q m] & Eq & Hin). cbn [fst] in Eq. subst q.
    destruct (O11 _ _ Hin) as (chq & Lq & _). rewrite FR in Lq. discriminate. }
  assert (WCH : achunk_wf ch).
  { split; [rewrite SZ; lia|]. destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl). split; [exact Hp| reflexivity].
    - destruct (HCs eq_refl) as (mb & -> & _). exact (sec_big n ltac:(lia) Hp). }
  pose proof (achunks_insert st st' (a_next st) ch FR LV QL1 QG1) as PA.
  pose proof (asec_insert_perm st st' (a_next st) ch FR LV QL1 QG1) as PS.
  split; [exact K1|].
  split; [exact (qshape_queues st st' QL1 QG1 O2)|].
  split.
  { eapply Permutation_Forall; [apply Permutation_sym; exact PA|]. constructor; [exact WCH| exact O3]. }
  split; [exact (alloc_cap_step PRIM_CAP ALLOC_CAP CNT_CAP st st' X HC O1 O2 O3 O4 O12 HPX O6 CV1)|].
  split.
  { (* a_nsec counts the live and the queued secondaries: at most |X| + 4177 *)
    destruct Hcap as (_ & A2 & _). rewrite app_nil_r in A2. unfold achunks in A2. rewrite nsecs_app in A2.
    pose proof O3 as W. unfold achunks in W. apply Forall_app in W as [_ WQ].
    destruct (qmem_state st 1 Hq O2 WQ) as [_ QS].
    pose proof (nsecs_le_len (map snd (map_to_list (a_live st)))) as NL. rewrite length_map in NL.
    assert (LX : (length (map_to_list (a_live st)) <= length X)%nat).
    { rewrite <- (length_map fst (map_to_list (a_live st))), <- (length_map fst X).
      apply List.NoDup_incl_length; [apply NoDup_ListNoDup; apply NoDup_fst_map_to_list|].
      intros k Hk. apply in_map_iff in Hk as ([k' v] & Ek & Hk). cbn [fst] in Ek. subst k'.
      apply in_map_iff. exists (k, chunk_size v). split; [reflexivity|]. apply O12.
      apply elem_of_map_to_list. apply list_elem_of_In. exact Hk. }
    assert (QQ : nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= 4177) by (unfold Q_CACHE, Q_MAX in QS; lia).
    assert (LL : nsecs (map snd (map_to_list (a_live st))) <= Z.of_nat (length X)) by lia.
    assert (NS : a_nsec st + K_CHUNKS_BLOCK <= CNT_CAP + QSEC + K_CHUNKS_BLOCK) by (unfold QSEC; lia).
    eapply Z.le_trans; [exact NR1|]. apply Z.max_lub; [exact O5| exact NS]. }
  split.
  { change (prim_sizesA ((a_next st, n) :: X)) with (prim_bytes n + prim_sizesA X). lia. }
  split; [exact KL1|].
  split.
  { (* the new secondary range, if any, is well formed and clear of the old ones and of RESV *)
    destruct O8 as (S1 & S2 & S3). unfold sec_ok.
    destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl) in PS. cbn [sec_iv app] in PS. split; [|split].
      + eapply Permutation_Forall; [apply Permutation_sym; exact PS| exact S1].
      + apply (FOP_perm _ _ (Permutation_sym PS)). exact S2.
      + eapply Permutation_Forall; [apply Permutation_sym; exact PS| exact S3].
    - destruct (HCs eq_refl) as (mb & Ech & Hok & Herr & Hav). rewrite Ech in PS. cbn [sec_iv app] in PS.
      set (ms := sec_map_size n) in *.
      assert (BIGN : 64512 < n) by exact (sec_big n ltac:(lia) Hp).
      pose proof (sec_map_size_bounds n ltac:(lia)) as MSB.
      pose proof (sec_map_size_pg n) as MSP.
      unfold mmap_answer_ok in Hok. rewrite Herr in Hok. cbn [orb] in Hok. rewrite !Bool.andb_true_iff in Hok.
      destruct Hok as [[[Hp0 Hal] Hce] Hlt]. apply Z.ltb_lt in Hp0. apply Z.eqb_eq in Hal. apply Z.leb_le in Hce.
      pose proof (rup_ge ms PG ltac:(unfold PG; lia)). pose proof ATOP_hi as AH. pose proof TASK_SIZE_val as TS.
      pose proof Hn as Hn'. unfold Q_MAX in Hn'.
      unfold avoids_all in Hav. rewrite forallb_forall in Hav.
      assert (CL : forall iv, In iv (RESV ++ asec_ranges st) -> ivd (mb, mb + ms) iv).
      { intros iv Hiv. specialize (Hav iv Hiv). unfold iv_clear in Hav. unfold ivd. cbn [fst snd].
        apply Bool.orb_true_iff in Hav as [Hv|Hv]; apply Z.leb_le in Hv; lia. }
      split; [|split].
      + eapply Permutation_Forall; [apply Permutation_sym; exact PS|]. constructor; [|exact S1].
        unfold sec_wf. cbn [fst snd]. unfold ms in *. split; [lia|]. split; [exact Hal|]. split; [lia|].
        split; [replace (mb + sec_map_size n - mb) with (sec_map_size n) by lia; exact MSP| lia].
      + apply (FOP_perm _ _ (Permutation_sym PS)). constructor; [|exact S2].
        rewrite Forall_forall. intros iv Hiv. apply CL. apply in_or_app. right. exact Hiv.
      + eapply Permutation_Forall; [apply Permutation_sym; exact PS|]. constructor; [|exact S3].
        rewrite Forall_forall. intros iv Hiv. apply CL. apply in_or_app. left. exact Hiv. }
  split; [exact MI1|]. split; [exact H1|].
  split.
  { intros q m [E|Hqx].
    - injection E as <- <-. exists ch. rewrite LV. split; [apply lookup_insert_eq| exact SZ].
    - destruct (O11 q m Hqx) as (chq & Lq & Sq). exists chq. split; [|exact Sq].
      rewrite LV. rewrite lookup_insert_ne; [exact Lq|]. intros E. subst q. rewrite FR in Lq. discriminate. }
  split.
  { intros q chq Lq. rewrite LV in Lq. apply lookup_insert_Some in Lq as [[<- <-]|[_ Lq]].
    - left. rewrite SZ. reflexivity.
    - right. exact (O12 q chq Lq). }
  split.
  { cbn [map fst]. constructor; [exact NIX| exact O13]. }
  constructor; [cbn [snd]; lia| exact O14].
Qed.

End AMallocOwnS.
