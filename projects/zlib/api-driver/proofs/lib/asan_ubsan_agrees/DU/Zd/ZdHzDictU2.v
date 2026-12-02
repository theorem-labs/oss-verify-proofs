(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 5, part 2 of 2): deflateSetDictionary keeps the
   new pair ZdHzNewU.HZ14. The twin of the HZ part of                                  , which keeps the old HZ.
   - the two error returns: only the stream is stored: the frame;
   - the run: part 1's HCV m, carried here through setdict's two insert loops (sdi_hcv, sdo_hcv) and its pieces
     (sd_pre, sd_cut: CLEAR_HASH leaves the empty set), for m = 1 (level 0 with one slide pending) and for m = 0
     (a level <> 0, where the entry clause is the intersection of PH's set and DRELh's; level 0 with no slide
     pending). SECOND EDITION (      ): the third bound `Ins p -> p + MIN_MATCH <= strstart + lookahead` rides in
     HCV; setdict's own loop inserts strstart .. strstart + lookahead - 3, each with its three bytes inside the data;
   - the SHARP BOUND of the result is free: setdict ends with `strstart += lookahead; insert = lookahead`, so
     strstart - insert of the result is the loop's strstart, and hc_inv bounds its set by that (sd_fin_hz14);
   - the result has lookahead = 0: FWQ14; matches is not written: HZ14's third conjunct is the entry's.
   Closing lemma: [setdict_hz14], from DREL, HZ14, strstart <= high_water and the shape SDS that the old row takes.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3 ZdDeqDictU4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U ZdHzSwitchU ZdHzDictU1.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** setdict_inner: n inserts from str on (ZdDeqDictU3.sdi_rel's twin for the hash clause) *)
Lemma sdi_hcv : forall f m sh ws hs s1 s2 str n X, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 ->
  (exists Ins, hc_inv Ins X ws (pend_view m ws hs (ds_head s1)) (pend_view m ws ws (ds_prev s1)) hs
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
               /\ prev_agree Ins X ws (ds_prev s1) (ds_prev s2)) ->
  0 <= str -> str <= X -> 1 <= n -> Z.of_nat f = n ->
  str + n + 2 <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1) -> str + n <= 65536 ->
  str + n + 2 <= ds_strstart s1 + ds_lookahead s1 ->
  exists Ins,
    hc_inv Ins (Z.max X (str + n)) ws (pend_view m ws hs (ds_head (fst (setdict_inner f s1 str n))))
      (pend_view m ws ws (ds_prev (fst (setdict_inner f s1 str n)))) hs
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (Z.max X (str + n)) ws (ds_prev (fst (setdict_inner f s1 str n)))
         (ds_prev (fst (setdict_inner f s2 str n))).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 str n X MS DX WG SD HC S0 SX N1 Nf Wn Wc WE.
  - exfalso. cbn in Nf. lia.
  - rewrite !sdi_step_eq.
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    assert (WG3 : WAG (hash_ins s1 str) (hash_ins s2 str)) by exact WG.
    assert (SD3 : SDI ws hs (hash_ins s1 str)) by (apply SDI_hash_ins; [exact SD | lia]).
    pose proof (sd_ws _ _ _ SD) as Bw.
    assert (Sh0 : 0 <= sh) by (destruct MS as [[_ E] | [_ E]]; lia).
    assert (Sh : ds_strstart (hash_ins s1 str) = ds_strstart s1) by reflexivity.
    assert (Lh : ds_lookahead (hash_ins s1 str) = ds_lookahead s1) by reflexivity.
    assert (Hh : ds_high_water (hash_ins s1 str) = ds_high_water s1) by reflexivity.
    assert (HC3 : exists Ins,
              hc_inv Ins (Z.max X (str + 1)) ws (pend_view m ws hs (ds_head (hash_ins s1 str)))
                (pend_view m ws ws (ds_prev (hash_ins s1 str))) hs
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart (hash_ins s1 str) + ds_lookahead (hash_ins s1 str))
              /\ prev_agree Ins (Z.max X (str + 1)) ws (ds_prev (hash_ins s1 str)) (ds_prev (hash_ins s2 str))).
    { destruct HC as (Ins & HCi & HE & PA).
      destruct (hash_ins_hcv m sh ws hs s1 s2 str Ins X (Z.max X (str + 1)) MS DX (sd_hcf _ _ _ SD) EW
                  ltac:(lia) ltac:(lia) ltac:(lia) HCi PA) as (HCi' & PA').
      exists (fun q => Ins q \/ (sh < str /\ q = str - sh)).
      split; [exact HCi' | split; [| exact PA']].
      (* the third bound: the new position has its three bytes below strstart + lookahead *)
      rewrite Sh, Lh. intros q [Iq | [_ ->]]; [exact (HE q Iq) | unfold MIN_MATCH; lia]. }
    destruct (Z.eqb_spec (n - 1) 0) as [E0 | E0]; cbn [negb].
    + cbv beta iota. cbn [fst snd]. replace (Z.max X (str + n)) with (Z.max X (str + 1)) by lia.
      rewrite Sh, Lh in HC3. exact HC3.
    + cbv beta iota.
      pose proof (IH m sh ws hs _ _ (str + 1) (n - 1) (Z.max X (str + 1)) MS DX3 WG3 SD3 HC3 ltac:(lia) ltac:(lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite Hh, Sh, Lh; lia) ltac:(lia) ltac:(rewrite Sh, Lh; lia))
        as HCr.
      replace (Z.max (Z.max X (str + 1)) (str + 1 + (n - 1))) with (Z.max X (str + n)) in HCr by lia.
      rewrite Sh, Lh in HCr. exact HCr.
Qed.

(* ===================================================================== *)
(** ** setdict_outer (ZdDeqDictU3.sdo_rel's twin for the hash clause) *)
Lemma sdo_hcv : forall f m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  ds_strstart s1 + ds_lookahead s1 <= ds_high_water s1 ->
  HCV m s1 s2 -> HCV m (setdict_outer f s1) (setdict_outer f s2).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 MS DX WG SD LM SH HV.
  - exact HV.
  - rewrite !sdo_step_eq.
    destruct (DRELx_eqs _ _ DX) as (_ & Q2 & Q3 & _). rewrite Q2, Q3. clear Q2 Q3.
    destruct (MIN_MATCH <=? ds_lookahead s1) eqn:LA; [| exact HV].
    apply Z.leb_le in LA.
    pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
    pose proof (hc_ws _ _ _ HF) as Hws. pose proof (hc_hs _ _ _ HF) as Hhs.
    set (n := ds_lookahead s1 - (MIN_MATCH - 1)) in *.
    assert (Nv : n = ds_lookahead s1 - 2) by (unfold n, MIN_MATCH; lia).
    assert (HC0 : exists Ins,
              hc_inv Ins (ds_strstart s1) ws (pend_view m ws hs (ds_head s1)) (pend_view m ws ws (ds_prev s1)) hs
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
              /\ prev_agree Ins (ds_strstart s1) ws (ds_prev s1) (ds_prev s2)).
    { destruct HV as (Ins & HCi & HE & PA). exists Ins. rewrite <- Hws, <- Hhs. exact (conj HCi (conj HE PA)). }
    unfold MIN_MATCH in LA.
    (* the inner loop's other facts, from the old row with no hash clause carried *)
    destruct (sdi_rel (Z.to_nat n) False ws hs s1 s2 (ds_strstart s1) n (ds_strstart s1) DX WG SD
                (fun q : False => False_ind _ q)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia) ltac:(lia) ltac:(lia))
      as (Er & Sr & DXi & WGi & SDi & _ & Fi & Ssi & Li & Hi & Ii).
    pose proof (sdi_hcv (Z.to_nat n) m sh ws hs s1 s2 (ds_strstart s1) n (ds_strstart s1) MS DX WG SD HC0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as HCi.
    cbv zeta in Er, Sr, DXi, WGi, SDi, Fi, Ssi, Li, Hi, Ii.
    set (i1 := setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n) in *.
    set (i2 := setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n) in *.
    rewrite Er, Sr.
    set (u1 := set_lookahead (set_strstart (fst i1) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    set (u2 := set_lookahead (set_strstart (fst i2) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    assert (DXu : DRELx u1 u2) by (apply DRELx_set_lookahead, DRELx_set_strstart; exact DXi).
    assert (HVu : HCV m u1 u2).
    { destruct HCi as (Ins & HCx & HEx & PAx). exists Ins. unfold u1, u2. pj.
      rewrite (hc_ws _ _ _ (sd_hcf _ _ _ SDi)), (hc_hs _ _ _ (sd_hcf _ _ _ SDi)). split; [| split].
      - apply (hc_inv_str_le _ _ _ _ _ _ _ HCx). lia.
      - (* strstart + lookahead is what it was: strstart + n + (MIN_MATCH - 1) *)
        intros p Ip. pose proof (HEx p Ip). unfold MIN_MATCH in *. lia.
      - apply (prev_agree_mono _ _ _ _ _ _ PAx). lia. }
    assert (WGu : WAG u1 u2).
    { unfold WAG in *. unfold u1, u2. pj. rewrite Hi, Ssi, Li in WGi.
      replace (ds_strstart s1 + n + (MIN_MATCH - 1)) with (ds_strstart s1 + ds_lookahead s1) by (unfold MIN_MATCH; lia).
      rewrite Hi. exact WGi. }
    assert (SDu : SDI ws hs u1) by (apply SDI_set_ss_la; [exact SDi | lia | unfold MIN_MATCH; lia | unfold MIN_MATCH; lia | lia]).
    assert (LMu : ds_level u1 <> 0 -> m = 0).
    { change (ds_level u1) with (ds_level (fst i1)). rewrite (sdf_level _ _ Fi). exact LM. }
    (* fill_window's other facts, from the old row: Q := (m = 0), with the clause HCB 0 that HCV 0 holds *)
    assert (HCq : m = 0 -> HCB 0 u1 u2).
    { intros E. clear - E HVu. subst m. exact (HCB_of_HCV0 _ _ HVu). }
    destruct (fw_rel (m = 0) 0 ws hs u1 u2 DXu HCq WGu SDu ltac:(lia) (fun N => conj (LMu N) eq_refl))
      as (DXf & _ & WGf & SDf & SFf & SLf).
    pose proof (fw_hcv m sh ws hs u1 u2 MS DXu WGu SDu LMu HVu) as HVf.
    assert (LMf : ds_level (fill_window u1) <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFf); exact LMu).
    exact (IH m sh ws hs _ _ MS DXf WGf SDf LMf SLf HVf).
Qed.

(* ===================================================================== *)
(** ** the pieces before the loops *)
Lemma sd_pre_hcv : forall m s1 s2 wrap d, HCV m s1 s2 -> HCV m (sd_pre s1 wrap d) (sd_pre s2 wrap d).
Proof. intros m s1 s2 wrap d HV. unfold sd_pre. cbv zeta. destruct (wrap =? 1); exact HV. Qed.

Lemma sd_cut_hcv : forall m ws hs s1 s2 wrap d, DRELx s1 s2 -> SDS ws hs s1 -> HCV m s1 s2 ->
  HCV m (fst (sd_cut s1 wrap d)) (fst (sd_cut s2 wrap d)).
Proof.
  intros m ws hs s1 s2 wrap d DX SD HV. unfold sd_cut.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & Q4 & _). rewrite Q4.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9]. pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  destruct (ds_w_size s1 <=? zlength d); cbn [fst snd]; [| exact HV].
  destruct (wrap =? 0); cbv zeta; cbn [fst snd]; [| exact HV].
  destruct (DRELx_clear_hash s1 s2 DX ltac:(lia)) as (_ & Zc).
  apply HCV_zero.
  - change (0 < ds_w_size s1). lia.
  - exact Zc.
Qed.

(* ===================================================================== *)
(** ** the last setters: the pair of the result, the sharp bound for free *)

(** the fields the pair reads, after setdict's last setters *)
Lemma sd_fin_proj : forall o sv wrap,
  ds_level (sd_fin2 (sd_fin1 o) sv wrap) = ds_level o
  /\ ds_matches (sd_fin2 (sd_fin1 o) sv wrap) = ds_matches o
  /\ ds_strstart (sd_fin2 (sd_fin1 o) sv wrap) = ds_strstart o + ds_lookahead o
  /\ ds_insert (sd_fin2 (sd_fin1 o) sv wrap) = ds_lookahead o
  /\ ds_w_size (sd_fin2 (sd_fin1 o) sv wrap) = ds_w_size o
  /\ ds_hash_size (sd_fin2 (sd_fin1 o) sv wrap) = ds_hash_size o
  /\ ds_head (sd_fin2 (sd_fin1 o) sv wrap) = ds_head o
  /\ ds_prev (sd_fin2 (sd_fin1 o) sv wrap) = ds_prev o
  /\ ds_lookahead (sd_fin2 (sd_fin1 o) sv wrap) = 0.
Proof.
  intros o sv wrap.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | split; [reflexivity | split; reflexivity]]]]]]].
Qed.

Lemma sd_fin_hz14 : forall o1 o2 sv1 sv2 w1 w2,
  0 <= ds_lookahead o1 ->
  (ds_level o1 <> 0 -> HCV 0 o1 o2) ->
  (ds_level o1 = 0 -> ds_matches o1 = 0 -> HCV 0 o1 o2) ->
  (ds_level o1 = 0 -> ds_matches o1 = 1 -> HCV 1 o1 o2) ->
  (ds_level o1 <> 0 -> ds_matches o1 = 0) ->
  HZ14 (sd_fin2 (sd_fin1 o1) sv1 w1) (sd_fin2 (sd_fin1 o2) sv2 w2).
Proof.
  intros o1 o2 sv1 sv2 w1 w2 LA HN H0 H1 HM.
  destruct (sd_fin_proj o1 sv1 w1) as (El & Em & Es & Ei & Ew & Eh & Ehd & Epv & Elk).
  destruct (sd_fin_proj o2 sv2 w2) as (_ & _ & _ & _ & _ & _ & _ & Epv2 & _).
  set (r1 := sd_fin2 (sd_fin1 o1) sv1 w1) in *. set (r2 := sd_fin2 (sd_fin1 o2) sv2 w2) in *. clearbody r1 r2.
  split; [| split; [| split]].
  - unfold HZn. rewrite El, Em, Es, Ei, Ew, Eh, Ehd, Epv, Epv2, Elk. intros L M.
    destruct (Z.eq_dec (ds_matches o1) 0) as [M0 | M0].
    + rewrite M0. destruct (H0 L M0) as (Ins & HC & HE & PA).
      exists Ins. split; [| split; [| split]].
      * apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
      * intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
      * intros p Ip. pose proof (HE p Ip). lia.
      * apply (prev_agree_mono' _ _ _ _ _ _ PA). lia.
    + assert (M1 : ds_matches o1 = 1) by lia. rewrite M1. destruct (H1 L M1) as (Ins & HC & HE & PA).
      exists Ins. split; [| split; [| split]].
      * apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
      * intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
      * intros p Ip. pose proof (HE p Ip). lia.
      * apply (prev_agree_mono' _ _ _ _ _ _ PA). lia.
  - unfold PH. rewrite El, Es, Ei, Ew, Eh, Ehd, Epv, Elk. intros N.
    destruct (HN N) as (Ins & HC & HE & PA). rewrite !pend_view_0 in HC.
    exists Ins. split; [| split].
    + apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
    + intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
    + intros p Ip. pose proof (HE p Ip). lia.
  - rewrite El, Em. exact HM.
  - intros _. exact (FWQ14_look0 r1 Elk).
Qed.

(* ===================================================================== *)
(** ** from the dictionary's cut to the result (ZdDeqDictU.sd_after_cut's twin) *)
Lemma sd_after_cut_hz14 : forall ws hs k1 k2 d w1 w2,
  DRELx k1 k2 -> SDS ws hs k1 -> ds_lookahead k1 = 0 -> ds_strstart k1 <= ds_high_water k1 ->
  (ds_level k1 <> 0 -> HCV 0 k1 k2) ->
  (ds_level k1 = 0 -> ds_matches k1 = 0 -> HCV 0 k1 k2) ->
  (ds_level k1 = 0 -> ds_matches k1 = 1 -> HCV 1 k1 k2) ->
  (ds_level k1 <> 0 -> ds_matches k1 = 0) ->
  (forall x, In x d -> 0 <= x < 256) ->
  HZ14 (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))) (ds_strm k1) w1)
       (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))) (ds_strm k2) w2).
Proof.
  intros ws hs k1 k2 d w1 w2 DX SD L0 SH HN H0 H1 HM DB.
  pose proof (ss_ws _ _ _ SD) as Bw.
  assert (B0 : 0 <= 0 <= ws) by lia.
  (* the walk's other facts, from the old rows: Q := "no slide is pending", with the clause HCB 0 of HCV 0 *)
  set (Q := (ds_level k1 <> 0 \/ ds_matches k1 = 0) : Prop).
  assert (HC : Q -> HCB 0 k1 k2).
  { intros q. apply HCB_of_HCV0. destruct (Z.eq_dec (ds_level k1) 0) as [Lz | N]; [| exact (HN N)].
    destruct q as [N | M0]; [exfalso; exact (N Lz) | exact (H0 Lz M0)]. }
  assert (LQ : ds_level k1 <> 0 -> Q /\ 0 = 0) by (intros N; split; [left; exact N | reflexivity]).
  destruct (sd_load_rel Q 0 ws hs k1 k2 d DX HC SD L0 SH DB) as (DXl & HCl & WGl & SDl & SGl).
  assert (Gl1 : ds_level (sd_load k1 d) = ds_level k1) by reflexivity.
  assert (Gl2 : ds_matches (sd_load k1 d) = ds_matches k1) by reflexivity.
  assert (LQl : ds_level (sd_load k1 d) <> 0 -> Q /\ 0 = 0) by (rewrite Gl1; exact LQ).
  destruct (fw_rel Q 0 ws hs _ _ DXl HCl WGl SDl B0 LQl) as (DXf & HCf & WGf & SDf & SFf & SHf).
  assert (LQf : ds_level (fill_window (sd_load k1 d)) <> 0 -> Q /\ 0 = 0) by (rewrite (sdf_level _ _ SFf); exact LQl).
  destruct (sdo_rel (Z.to_nat (zlength d + 2)) Q 0 ws hs _ _ DXf HCf WGf SDf B0 LQf SHf)
    as (DXo & HCo & WGo & SDo & SFo & SHo).
  assert (SFall : sdf (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = sdf (sd_load k1 d))
    by (rewrite SFo, SFf; reflexivity).
  assert (Glv : ds_level (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = ds_level k1)
    by (rewrite (sdf_level _ _ SFall); exact Gl1).
  assert (Gmt : ds_matches (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = ds_matches k1)
    by (unfold sdf in SFall; injection SFall; intros; congruence).
  (* the clause in the view of m pending slides, through the load, fill_window and the outer loop *)
  assert (GEN : forall m sh, MSH m sh ws -> (ds_level k1 <> 0 -> m = 0) -> HCV m k1 k2 ->
                HCV m (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))
                      (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))).
  { intros m sh MS LM HV.
    assert (HVl : HCV m (sd_load k1 d) (sd_load k2 d)) by exact HV.
    assert (LMl : ds_level (sd_load k1 d) <> 0 -> m = 0) by (rewrite Gl1; exact LM).
    pose proof (fw_hcv m sh ws hs _ _ MS DXl WGl SDl LMl HVl) as HVf.
    assert (LMf : ds_level (fill_window (sd_load k1 d)) <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFf); exact LMl).
    exact (sdo_hcv (Z.to_nat (zlength d + 2)) m sh ws hs _ _ MS DXf WGf SDf LMf SHf HVf). }
  assert (MS0 : MSH 0 0 ws) by (left; split; reflexivity).
  assert (MS1 : MSH 1 ws ws) by (right; split; reflexivity).
  set (o1 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) in *.
  set (o2 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d))) in *.
  clearbody o1 o2.
  apply sd_fin_hz14.
  - exact (sd_la _ _ _ SDo).
  - intros N. rewrite Glv in N. exact (GEN 0 0 MS0 (fun _ => eq_refl) (HN N)).
  - intros Lz M0. rewrite Glv in Lz. rewrite Gmt in M0. exact (GEN 0 0 MS0 (fun _ => eq_refl) (H0 Lz M0)).
  - intros Lz M1. rewrite Glv in Lz. rewrite Gmt in M1.
    exact (GEN 1 ws MS1 (fun N => False_ind _ (N Lz)) (H1 Lz M1)).
  - intros N. rewrite Glv in N. rewrite Gmt. exact (HM N).
Qed.

(* ===================================================================== *)
(** ** the row: deflateSetDictionary keeps the pair *)
Theorem setdict_hz14 : forall ds1 ds2 zc dict ws hs,
  DREL ds1 ds2 -> HZ14 ds1 ds2 -> ds_strstart ds1 <= ds_high_water ds1 ->
  (ds_lookahead ds1 = 0 -> SDS ws hs ds1) ->
  (forall x, In x dict -> 0 <= x < 256) ->
  HZ14 (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict ws hs DR (HN & HP & HM & HQ) SH SD0 DB.
  rewrite !sdm_eq. cbv zeta.
  set (cs := cstrm_of_call zc).
  assert (DX : DREL (set_strm ds1 cs) (set_strm ds2 cs)) by (apply set_strm_relh; exact DR).
  rewrite (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck (set_strm ds1 cs)) eqn:Ck.
  { cbn [fst snd]. apply (HZ14_by ds1 ds2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  pose proof (DRELx_of _ _ _ DX) as DXx.
  destruct (DRELx_eqs _ _ DXx) as (_ & El & _).
  destruct (DRELx_eqs2 _ _ DXx) as (Ew & Es & _).
  rewrite El, Ew, Es. clear El Ew Es.
  destruct (_ || _) eqn:RF.
  { cbn [fst snd]. apply (HZ14_by ds1 ds2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  apply orb_false_iff in RF. destruct RF as [_ RF]. apply negb_false_iff, Z.eqb_eq in RF.
  pose proof (SD0 RF) as SD.
  (* the entry clause in the three cases, on the states as they come *)
  assert (HVn : ds_level ds1 <> 0 -> HCV 0 ds1 ds2).
  { (* PH's set (the bounds) and DRELh's (the agreement), intersected *)
    intros N. destruct (HP N) as (I1 & HC1 & _ & HE1).
    destruct (HCB_of_DRELh 0 ds1 ds2 DR N) as (I2 & HC2 & PA2). rewrite Z.add_0_r in HC2, PA2.
    exists (fun p => I1 p /\ I2 p). rewrite !pend_view_0. split; [| split].
    - exact (hc_inv_inter' _ _ _ _ _ _ _ HC1 HC2).
    - intros p [P1 _]. exact (HE1 p P1).
    - intros p [_ P2] W. exact (PA2 p P2 W). }
  assert (HV0 : ds_level ds1 = 0 -> ds_matches ds1 = 0 -> HCV 0 ds1 ds2).
  { intros L0 M0. destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & HE & PA). rewrite M0 in HC.
    exists Ins. exact (conj HC (conj HE PA)). }
  assert (HV1 : ds_level ds1 = 0 -> ds_matches ds1 = 1 -> HCV 1 ds1 ds2).
  { intros L0 M1. destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & HE & PA). rewrite M1 in HC.
    exists Ins. exact (conj HC (conj HE PA)). }
  set (x1 := set_strm ds1 cs) in *. set (x2 := set_strm ds2 cs) in *.
  set (wrap := ds_wrap x1).
  (* the hash clause the old rows carry: offset 0 on the raw arrays, at a level <> 0 and with no slide pending *)
  set (Q := (ds_level ds1 <> 0 \/ ds_matches ds1 = 0) : Prop).
  assert (HC0 : Q -> HCB 0 x1 x2).
  { intros q. destruct (Z.eq_dec (ds_level ds1) 0) as [L0 | N]; [| exact (HCB_of_DRELh 0 x1 x2 DX N)].
    destruct q as [N | M0]; [exfalso; exact (N L0) |].
    destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & _ & PA).
    rewrite M0, !pend_view_0 in HC.
    exists Ins. rewrite Z.add_0_r. exact (conj HC PA). }
  assert (SDx : SDS ws hs x1) by (apply (SDS_by ws hs ds1); [exact SD | reflexivity]).
  destruct (sd_pre_rel Q 0 ws hs x1 x2 wrap dict DXx HC0 SDx) as (DXp & HCp & SDp & SGp & Lp & Sp & Hp).
  cbv zeta in DXp, HCp, SDp, SGp, Lp, Sp, Hp.
  set (p1 := sd_pre x1 wrap dict) in *. set (p2 := sd_pre x2 wrap dict) in *.
  destruct (sd_cut_rel Q 0 ws hs p1 p2 wrap dict DXp HCp SDp ltac:(rewrite Lp; exact RF) ltac:(rewrite Sp, Hp; exact SH))
    as (Ec & DXc & HCc & SDc & SGc & Lc & SHc & INc).
  cbv zeta in Ec, DXc, HCc, SDc, SGc, Lc, SHc, INc.
  (* the clause in the view of m pending slides, through the adler store and the cut *)
  assert (GEN : forall m, HCV m ds1 ds2 -> HCV m (fst (sd_cut p1 wrap dict)) (fst (sd_cut p2 wrap dict))).
  { intros m HV. apply (sd_cut_hcv m ws hs p1 p2 wrap dict DXp SDp). unfold p1, p2. apply sd_pre_hcv. exact HV. }
  assert (SGk : sdg (fst (sd_cut p1 wrap dict)) = sdg ds1) by (rewrite SGc, SGp; reflexivity).
  unfold sdg in SGk. injection SGk as G1 G2 G3 G4 G5 G6.
  rewrite !sd_mainp_eq. fold p1 p2. rewrite Ec. cbn [fst snd].
  apply (sd_after_cut_hz14 ws hs _ _ _ wrap wrap DXc SDc Lc SHc).
  - intros N. apply GEN. apply HVn. congruence.
  - intros L0 M0. apply GEN. apply HV0; congruence.
  - intros L0 M1. apply GEN. apply HV1; congruence.
  - intros N. rewrite G2. apply HM. congruence.
  - exact (fun x H => DB x (INc x H)).
Qed.
