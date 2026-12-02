(*         (Part D unit E, cell E17,           ): DEQ congruence of deflateParams (ledger DEQ_deflateParams).
   - deflateParams_switch keeps DEQs: on a 0 -> nonzero switch it re-enables DREL's hash clause from HZ, sliding or
     clearing the hash when the stored path left that pending (matches 1 / 2);
   - the call ([deq_params_ok]) over             's deflate row taken abstractly (DPRE / DEQ_DEFLATE, the        form)
     plus DSH_DEFLATE, the shape of deflate's new state that the switch reads.
   r3 (ZdDeqU r3's DEQs): the switch keeps dcells (its slide writes wrap16 values, its clear zeroes head) and needs no
   lookahead fact, so the no-flush path needs no last_flush argument. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqBaseU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeqResetU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzDefl0U ZdHzSwitchU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** the single-state facts the switch's slide / clear need *)
Definition dshape0 (s : deflate_state) : Prop :=
  arr_len (ds_head s) = ds_hash_size s /\ arr_len (ds_prev s) = ds_w_size s /\ 0 < ds_w_size s /\ 0 <= ds_hash_size s
  /\ 0 <= ds_strstart s <= 65536.

Lemma HZ_nz : forall t1 t2, ds_level t1 <> 0 -> HZ t1 t2.
Proof. intros t1 t2 N L0. exfalso. exact (N L0). Qed.

Ltac tune_relh := apply set_strategy_relh, set_max_chain_length_relh, set_nice_match_relh, set_good_match_relh,
                    set_max_lazy_match_relh.

(** ** the switch keeps DREL and HZ *)
Lemma switch_rel : forall s1 s2 level strategy, DREL s1 s2 -> HZ s1 s2 -> dshape0 s1 ->
  DREL (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy)
  /\ HZ (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy).
Proof.
  intros s1 s2 level strategy DR HZ0 (Lh & Lp & Wp & Hs0 & Ss).
  destruct (core_eqs _ _ _ DR) as (Lv & Mt & Hs & Ws & St).
  assert (Lp2 : arr_len (ds_prev s2) = ds_w_size s1) by (destruct DR as (_ & _ & _ & (_ & L & _) & _); lia).
  unfold deflateParams_switch. rewrite Lv, Mt.
  destruct (Z.eqb (ds_level s1) level) eqn:EL; cbn [negb].
  { split; [apply set_strategy_relh; exact DR | exact HZ0]. }
  apply Z.eqb_neq in EL.
  destruct (configuration_table level) as [[[g l] n] c].
  destruct (Z.eqb (ds_level s1) 0 && negb (Z.eqb (ds_matches s1) 0)) eqn:EM.
  - apply andb_true_iff in EM. destruct EM as [E0 EM]. apply Z.eqb_eq in E0. apply negb_true_iff, Z.eqb_neq in EM.
    split; [| apply HZ_nz; pj; lia].
    destruct (Z.eqb (ds_matches s1) 1) eqn:E1.
    + (* one pending slide *)
      apply Z.eqb_eq in E1.
      tune_relh. apply set_level_relh; [apply set_matches_relh, slide_hash_relh0; [exact DR | exact E0 | lia] |].
      intros _. rewrite !slide_hash_eq. pj.
      destruct (HZ0 E0 ltac:(lia)) as (Ins & HC & PA). rewrite E1 in HC, PA.
      exists (fun p => Ins (p + ds_w_size s1) /\ 0 < p). split.
      * replace (ds_strstart s1 + 0) with (ds_strstart s1 + 1 * ds_w_size s1 - ds_w_size s1) by lia.
        apply hc_inv_slide'; [exact HC | exact Wp | lia | exact Hs0 | lia | lia].
      * replace (ds_strstart s1 + 0) with (ds_strstart s1 + 1 * ds_w_size s1 - ds_w_size s1) by lia.
        rewrite Ws. apply slide_hash_loop_prev_agree; [rewrite Z2Nat.id; lia | exact Wp | exact Lp | exact Lp2 | exact PA].
    + (* a pending clear *)
      destruct (clear_hash_relh 0 s1 s2 DR Lh) as (DRc & Zc).
      tune_relh. apply set_level_relh; [apply set_matches_relh; exact DRc |].
      intros _. exists (fun _ => False). split; [| intros p []].
      apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
  - (* no hash operation *)
    assert (M0 : ds_level s1 = 0 -> ds_matches s1 = 0).
    { intros E0. rewrite E0 in EM. cbn [Z.eqb andb] in EM. apply negb_false_iff, Z.eqb_eq in EM. exact EM. }
    split.
    + tune_relh. apply set_level_relh; [exact DR |]. intros _.
      destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0].
      * destruct (HZ0 E0 ltac:(rewrite (M0 E0); lia)) as (Ins & HC & PA). rewrite (M0 E0), Z.mul_0_l in HC, PA.
        exists Ins. split; [exact HC | exact PA].
      * destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR). exact (PR N0).
    + destruct (Z.eq_dec level 0) as [Z0 | NZ]; [| apply HZ_nz; pj; exact NZ].
      unfold HZ. pj. intros _ Mr.
      assert (N0 : ds_level s1 <> 0) by lia.
      destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR).
      destruct (PR N0) as (Ins & HC & PA). rewrite Z.add_0_r in HC, PA.
      exists Ins. split.
      * apply (hc_inv_str_le _ (ds_strstart s1)); [exact HC | nia].
      * apply (prev_agree_mono _ (ds_strstart s1)); [exact PA | nia].
Qed.

(** ** zlib 1.4 (                 , the HZ restatement): the switch keeps DREL and the pair ZdHzNewU.HZ14
    - the level stays: only the strategy is stored: the frame;
    - level 0 with one slide pending (matches = 1): the switch runs slide_hash; DRELh's hash clause and the new
      state's PH come from HZn over the slid arrays (ZdHzSwitchU.HZn_m1_slid), with the two bounds kept;
    - level 0 with a clear pending (matches >= 2): CLEAR_HASH, the empty set;
    - no hash operation, to a level <> 0: from HZn at matches = 0 (level 0 before) or from PH (level <> 0 before);
    - no hash operation, from a level <> 0 to level 0: HZn of the new state at matches = 0 (HZ14's third conjunct)
      from PH (the bounds) and DRELh's hash clause (the agreement), on the intersection of their two inserted sets.
    ONE premise: a state that LEAVES level 0 has nothing buffered, which gives FWQ14 of the new state. At
    deflateParams' two switch sites: after the inner Z_BLOCK flush, Params' own BUF_ERROR check (`strstart -
    block_start + lookahead = 0`); without the flush, a change of the func class is refused by driver patch D2
    unless nothing is looked ahead (ZdParamsU.d2_window), and with the same func class level 0 stays 0. *)
Lemma switch_rel14 : forall s1 s2 level strategy, DREL s1 s2 -> HZ14 s1 s2 -> dshape0 s1 ->
  (ds_level s1 = 0 -> ds_level s1 <> level -> ds_lookahead s1 = 0) ->
  DREL (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy)
  /\ HZ14 (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy).
Proof.
  intros s1 s2 level strategy DR (HN & HP & HM & HQ) (Lh & Lp & Wp & Hs0 & Ss) LK0.
  destruct (core_eqs _ _ _ DR) as (Lv & Mt & Hs & Ws & St).
  assert (Lp2 : arr_len (ds_prev s2) = ds_w_size s1) by (destruct DR as (_ & _ & _ & (_ & L & _) & _); lia).
  unfold deflateParams_switch. rewrite Lv, Mt.
  destruct (Z.eqb (ds_level s1) level) eqn:EL; cbn [negb].
  { split; [apply set_strategy_relh; exact DR |].
    apply (HZ14_by s1 s2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  apply Z.eqb_neq in EL.
  (* FWQ14 of the first state: carried at a level <> 0, from the premise at level 0 *)
  assert (FQ : FWQ14 s1).
  { destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0]; [exact (FWQ14_look0 s1 (LK0 E0 EL)) | exact (HQ N0)]. }
  destruct (configuration_table level) as [[[g l] n] c].
  destruct (Z.eqb (ds_level s1) 0 && negb (Z.eqb (ds_matches s1) 0)) eqn:EM.
  - apply andb_true_iff in EM. destruct EM as [E0 EM]. apply Z.eqb_eq in E0. apply negb_true_iff, Z.eqb_neq in EM.
    destruct (Z.eqb (ds_matches s1) 1) eqn:E1.
    + (* one pending slide: slide_hash runs *)
      apply Z.eqb_eq in E1.
      destruct (HZn_m1_slid s1 s2 HN E0 E1 Wp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (Ins & HC & HB & HE & PA).
      split.
      * tune_relh. apply set_level_relh; [apply set_matches_relh, slide_hash_relh0; [exact DR | exact E0 | lia] |].
        intros _. rewrite !slide_hash_eq. pj. rewrite Z.add_0_r, Ws.
        exists Ins. split; [exact HC | exact PA].
      * apply HZ14_nz.
        -- pj. lia.
        -- rewrite !slide_hash_eq. pj. exists Ins. split; [exact HC | split; [exact HB | exact HE]].
        -- pj. reflexivity.
        -- apply (FWQ14_by s1); [rewrite !slide_hash_eq; pj; reflexivity | rewrite !slide_hash_eq; pj; reflexivity
                                | exact FQ].
    + (* a pending clear *)
      destruct (clear_hash_relh 0 s1 s2 DR Lh) as (DRc & Zc).
      split.
      * tune_relh. apply set_level_relh; [apply set_matches_relh; exact DRc |].
        intros _. exists (fun _ => False). split; [| intros p []].
        apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
      * apply HZ14_nz.
        -- pj. lia.
        -- exists (fun _ : Z => False). split; [| split; intros p []].
           apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
        -- pj. reflexivity.
        -- apply (FWQ14_by s1); [reflexivity | reflexivity | exact FQ].
  - (* no hash operation *)
    assert (M0 : ds_level s1 = 0 -> ds_matches s1 = 0).
    { intros E0. rewrite E0 in EM. cbn [Z.eqb andb] in EM. apply negb_false_iff, Z.eqb_eq in EM. exact EM. }
    split.
    + tune_relh. apply set_level_relh; [exact DR |]. intros _.
      destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0].
      * destruct (HN E0 ltac:(rewrite (M0 E0); lia)) as (Ins & HC & HB & HE & PA).
        rewrite (M0 E0), !pend_view_0 in HC. rewrite Z.add_0_r.
        exists Ins. split; [exact HC | exact PA].
      * destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR). exact (PR N0).
    + destruct (Z.eq_dec level 0) as [Z0 | NZ].
      * (* from a level <> 0 to level 0: no slide is pending (HZ14's third part); PH's bounds, DRELh's agreement *)
        assert (N0 : ds_level s1 <> 0) by lia.
        pose proof (HM N0) as M1.
        apply HZ14_z; [pj; exact Z0 |].
        apply HZn_m0; [pj; exact M1 |]. intros _. pj.
        destruct (HP N0) as (I1 & HC1 & HB1 & HE1).
        destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR).
        destruct (PR N0) as (I2 & HC2 & PA2). rewrite Z.add_0_r in HC2, PA2.
        exists (fun p => I1 p /\ I2 p). split; [| split; [| split]].
        -- exact (hc_inv_inter' _ _ _ _ _ _ _ HC1 HC2).
        -- intros p [P1 _]. exact (HB1 p P1).
        -- intros p [P1 _]. exact (HE1 p P1).
        -- intros p [_ P2] W. exact (PA2 p P2 W).
      * (* to a level <> 0 *)
        apply HZ14_nz.
        -- pj. exact NZ.
        -- pj. destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0].
           ++ destruct (HN E0 ltac:(rewrite (M0 E0); lia)) as (Ins & HC & HB & HE & PA).
              rewrite (M0 E0), !pend_view_0 in HC. exists Ins. split; [exact HC | split; [exact HB | exact HE]].
           ++ exact (HP N0).
        -- pj. destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0]; [exact (M0 E0) | exact (HM N0)].
        -- apply (FWQ14_by s1); [reflexivity | reflexivity | exact FQ].
Qed.

(** the scalars the switch leaves alone, and its level *)
Lemma switch_fields : forall s level strategy,
  ds_level (deflateParams_switch s level strategy) = level
  /\ ds_strstart (deflateParams_switch s level strategy) = ds_strstart s
  /\ ds_lookahead (deflateParams_switch s level strategy) = ds_lookahead s
  /\ ds_high_water (deflateParams_switch s level strategy) = ds_high_water s
  /\ ds_window_size (deflateParams_switch s level strategy) = ds_window_size s
  /\ ds_pending (deflateParams_switch s level strategy) = ds_pending s
  /\ ds_pending_out (deflateParams_switch s level strategy) = ds_pending_out s
  /\ ds_block_start (deflateParams_switch s level strategy) = ds_block_start s
  /\ ds_last_flush (deflateParams_switch s level strategy) = ds_last_flush s.
Proof.
  intros s level strategy. unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level) eqn:EL; cbn [negb].
  - apply Z.eqb_eq in EL. pj. split; [exact EL|]. repeat split; reflexivity.
  - destruct (configuration_table level) as [[[g l] n] c].
    destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0));
      [destruct (Z.eqb (ds_matches s) 1); [rewrite slide_hash_eq | unfold clear_hash; cbv zeta] |]; pj;
      repeat split; reflexivity.
Qed.

(** r16 (GZE, DEQs' 8th conjunct): the switch keeps status and gzindex *)
Lemma switch_sgz : forall s level strategy,
  ds_status (deflateParams_switch s level strategy) = ds_status s
  /\ ds_gzindex (deflateParams_switch s level strategy) = ds_gzindex s.
Proof.
  intros s level strategy. unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level) eqn:EL; cbn [negb].
  - pj. split; reflexivity.
  - destruct (configuration_table level) as [[[g l] n] c].
    destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0));
      [destruct (Z.eqb (ds_matches s) 1); [rewrite slide_hash_eq | unfold clear_hash; cbv zeta] |]; pj;
      split; reflexivity.
Qed.

(*             speed: dcells through the switch's setters, over a variable state (g10: `exact` of the slide / clear
   lemma against the setters over slide_hash s / clear_hash s took 2.7 s u each, the Qed 5.3 s) *)
Lemma dcells_sw : forall Y a b c d e f g, dcells Y ->
  dcells (set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
            (set_level (set_matches Y a) b) c) d) e) f) g).
Proof. intros Y a b c d e f g H. exact H. Qed.

(** the cell ranges through the switch: its slide writes wrap16 values, its clear zeroes head *)
Lemma switch_dcells : forall s level strategy, dcells s -> dshape0 s -> dcells (deflateParams_switch s level strategy).
Proof.
  intros s level strategy DC (Lh & Lp & Wp & Hs0 & Ss). unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level); cbn [negb]; [exact DC|].
  destruct (configuration_table level) as [[[g l] n] c].
  destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0)); [destruct (Z.eqb (ds_matches s) 1)|].
  - apply dcells_sw. exact (slide_hash_dcells s DC ltac:(lia) ltac:(lia)).
  - apply dcells_sw. exact (clear_hash_dcells s DC Lh).
  - exact DC.
Qed.

(** ** DEQs through the switch. zlib 1.4 (the HZ restatement): one premise, a state that leaves level 0 has nothing
    buffered (see switch_rel14) *)
Lemma switch_deqs : forall s1 s2 level strategy, DEQs s1 s2 -> dshape0 s1 ->
  (ds_level s1 = 0 -> ds_level s1 <> level -> ds_lookahead s1 = 0) ->
  DEQs (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy).
Proof.
  intros s1 s2 level strategy (DR & HZ0 & PZ & BS & LA & DC & SH & GZ) SH0 LK0.
  destruct (switch_rel14 s1 s2 level strategy DR HZ0 SH0 LK0) as (DR' & HZ').
  destruct (switch_fields s1 level strategy) as (Lv & e3 & e8 & e11 & e12 & e9 & e10 & e13 & e14).
  split; [exact DR'|]. split; [exact HZ' | split; [| split; [| split; [| split]]]].
  - rewrite e9, e10. exact PZ.
  - rewrite e13, e3. exact BS.
  - rewrite e8. exact LA.
  - exact (switch_dcells s1 level strategy DC SH0).
  - split; [rewrite e3, e11; exact SH|].
    destruct (switch_sgz s1 level strategy) as (S1 & G1). destruct (switch_sgz s2 level strategy) as (_ & G2).
    exact (deq_gze_keep _ _ _ _ GZ S1 G1 G2).
Qed.

(** deflate() as the driver calls it, through deflate_core_g on the call's stream *)
Lemma deflate_gm_eq : forall gzh ds zc f, deflate_gm gzh ds zc f =
  (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f),
   zret_of_cs (ds_strm (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)))
              (snd (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f))).
Proof. intros. unfold deflate_gm. cbv zeta. destruct (deflate_core_g _ _ _); reflexivity. Qed.

Lemma cfg_func_0 : forall l, cfg_func l = 0 -> l = 0.
Proof. intros l. unfold cfg_func. destruct (l =? 0) eqn:E; [intros _; apply Z.eqb_eq; exact E|]. destruct (l <=? 3); discriminate. Qed.

(** ** the row, over             's deflate row (E1b(2)) taken abstractly: DPRE is its premise, DEQ_DEFLATE its
    statement (the        form), DSH_DEFLATE the shape of deflate's new state that the switch's slide / clear read
    (array lengths, sizes, strstart's range: none of them is in DEQs) *)
Section PARAMS.
  Variable DPRE : deflate_state -> ZCall -> Z -> Prop.
  Hypothesis DEQ_DEFLATE : forall gzh ds1 ds2 zc f, DPRE ds1 zc f -> DEQs ds1 ds2 ->
    snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
    /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
  Hypothesis DSH_DEFLATE : forall gzh ds zc f, DPRE ds zc f -> dshape0 ds -> dshape0 (fst (deflate_gm gzh ds zc f)).

  (* zlib 1.4 (the HZ restatement): one premise for the switch WITHOUT the flush that leaves level 0 (possible only
     at last_flush = -2, where the func class may change unflushed): nothing is buffered. The arm has it from driver
     patch D2 (ZdParamsU.d2_window). After the flush the fact is Params' own BUF_ERROR check. *)
  Theorem deq_params_core : forall gzh ds1 ds2 zc level strategy, DEQs ds1 ds2 -> dshape0 ds1 -> DPRE ds1 zc Z_BLOCK ->
    (ds_level ds1 = 0 -> ds_last_flush ds1 = -2 -> ds_lookahead ds1 = 0) ->
    snd (deflateParams_pm gzh ds1 zc level strategy) = snd (deflateParams_pm gzh ds2 zc level strategy)
    /\ DEQs (fst (deflateParams_pm gzh ds1 zc level strategy)) (fst (deflateParams_pm gzh ds2 zc level strategy)).
  Proof.
    intros gzh ds1 ds2 zc level strategy DQ SH DP NB.
    pose proof DQ as (DR & _).
    destruct (DEQ_DEFLATE gzh ds1 ds2 zc Z_BLOCK DP DQ) as (RD & DQD).
    pose proof (DSH_DEFLATE gzh ds1 zc Z_BLOCK DP SH) as SHD.
    rewrite !deflate_gm_eq in RD, DQD. rewrite deflate_gm_eq in SHD. cbn [fst snd] in RD, DQD, SHD.
    unfold deflateParams_pm, deflateParams_pcore. cbv zeta.
    set (x1 := set_strm ds1 (cstrm_of_call zc)) in *. set (x2 := set_strm ds2 (cstrm_of_call zc)) in *.
    assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
    assert (DQX : DEQs x1 x2).
    { apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
      pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity. }
    rewrite (deflateStateCheck_rel _ _ _ DX).
    pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
    destruct (deflateStateCheck x1).
    { cbv beta iota. cbn [fst snd]. split; [rewrite (strm_eq _ _ _ DX); reflexivity | exact DQX]. }
    set (lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level).
    destruct ((lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy)).
    { cbv beta iota. cbn [fst snd]. split; [rewrite (strm_eq _ _ _ DX); reflexivity | exact DQX]. }
    replace (ds_strategy x2) with (ds_strategy x1) by congruence.
    replace (ds_level x2) with (ds_level x1) by congruence.
    replace (ds_last_flush x2) with (ds_last_flush x1) by congruence.
    destruct ((negb (strategy =? ds_strategy x1) || negb (cfg_func (ds_level x1) =? cfg_func lv))
              && negb (ds_last_flush x1 =? -2)) eqn:FL.
    - (* the inner flush *)
      destruct (deflate_core_g gzh x1 Z_BLOCK) as [y1 e1] eqn:G1, (deflate_core_g gzh x2 Z_BLOCK) as [y2 e2] eqn:G2.
      cbn [fst snd] in RD, DQD, SHD.
      assert (Ee : e2 = e1) by (apply (f_equal zr_rc) in RD; cbn in RD; congruence). subst e2.
      pose proof DQD as (DY & _).
      pose proof (proj1 DY) as CY. unfold dcoreq in CY. injection CY; intros.
      replace (ds_strm y2) with (ds_strm y1) by congruence.
      replace (ds_strstart y2) with (ds_strstart y1) by congruence.
      replace (ds_block_start y2) with (ds_block_start y1) by congruence.
      replace (ds_lookahead y2) with (ds_lookahead y1) by congruence.
      destruct (e1 =? Z_STREAM_ERROR).
      { cbv beta iota. cbn [fst snd]. split; [rewrite (strm_eq _ _ _ DY); reflexivity | exact DQD]. }
      destruct (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0)) eqn:BE.
      { cbv beta iota. cbn [fst snd]. split; [rewrite (strm_eq _ _ _ DY); reflexivity | exact DQD]. }
      cbv beta iota. cbn [fst snd].
      (* nothing is buffered after the flush: Params' BUF_ERROR check *)
      assert (LKy : ds_level y1 = 0 -> ds_level y1 <> lv -> ds_lookahead y1 = 0).
      { intros _ _. apply orb_false_iff in BE. destruct BE as [_ BE]. apply negb_false_iff, Z.eqb_eq in BE.
        pose proof DQD as (_ & _ & _ & BSy & LAy & _). lia. }
      pose proof (switch_deqs y1 y2 lv strategy DQD SHD LKy) as DQS.
      split; [rewrite (strm_eq _ _ _ (proj1 DQS)); reflexivity | exact DQS].
    - (* no flush *)
      cbv beta iota. cbn [fst snd].
      (* level 0 is left unflushed only at last_flush = -2 (the same func class keeps level 0 at 0) *)
      assert (LKx : ds_level x1 = 0 -> ds_level x1 <> lv -> ds_lookahead x1 = 0).
      { intros L0 NL. apply andb_false_iff in FL. destruct FL as [FL | FL].
        - exfalso. apply orb_false_iff in FL. destruct FL as [_ FL]. apply negb_false_iff, Z.eqb_eq in FL.
          rewrite L0 in FL. apply NL. rewrite L0. symmetry. apply cfg_func_0. rewrite <- FL. reflexivity.
        - apply negb_false_iff, Z.eqb_eq in FL. exact (NB L0 FL). }
      pose proof (switch_deqs x1 x2 lv strategy DQX SH LKx) as DQS.
      split; [rewrite (strm_eq _ _ _ (proj1 DQS)); reflexivity | exact DQS].
  Qed.

  (** the row with the twin's shape as ZdLiftU r2 takes it for the other state-changing rows (                     the
      Params lift, when it exists, takes the same premise) *)
  Theorem deq_params_ok : forall gzh ds1 ds2 zc level strategy, DPRE ds1 zc Z_BLOCK ->
    ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) ->
    (ds_level ds1 = 0 -> ds_last_flush ds1 = -2 -> ds_lookahead ds1 = 0) -> DEQs ds1 ds2 ->
    snd (deflateParams_pm gzh ds1 zc level strategy) = snd (deflateParams_pm gzh ds2 zc level strategy)
    /\ DEQs (fst (deflateParams_pm gzh ds1 zc level strategy)) (fst (deflateParams_pm gzh ds2 zc level strategy)).
  Proof.
    intros gzh ds1 ds2 zc level strategy DP SZ TL IV NB DQ.
    destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & Lp & Wp & Hs & Ss & _).
    exact (deq_params_core gzh ds1 ds2 zc level strategy DQ (conj Lh (conj Lp (conj Wp (conj Hs Ss)))) DP NB).
  Qed.
End PARAMS.
