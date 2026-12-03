(** * J2M2.M2L0Win — deflate_stored's window bookkeeping after the copy loop, at level 0, on M2's open state
      (pc-inflate,           , J2-M2 level 0)

    - [HVl_wu]: the hash invariant through [dst_win_update] (append; slide then append, the slide parked;
      supplant, the hash cleared);
    - [win_update_l2]: from the call's open state and the loop's invariant, the update and [dst_highwater] give back
      the level-0 open state with a drained queue (M1 level 0's [win_update_l0] for the window, plus the item chain,
      the tiling, and DsInv at the view rebuilt). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Frame M1L0Session M1L0Dec M1L0Frame
  M1L0Step M1L0Trip M1L0Loop M1L0Win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Inv M2Frame M2L0Session M2L0View M2L0Hash
  M2L0Step M2L0Trip M2L0Loop.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Field facts *)

Lemma item_evs_sd : forall blks, item_evs (map SStoredD blks) = [].
Proof. induction blks as [|d r IH]; [reflexivity | cbn [map item_evs]; exact IH]. Qed.

Lemma blit_below : forall dat base w, arr_eq_on w (win_blit dat base w) 0 base.
Proof.
  intros dat base w i Hi. unfold win_blit. cbv zeta.
  replace ((base <=? i) && _) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
  reflexivity.
Qed.

Lemma HVl_bs : forall g m l x, HVl g m l -> HVl g m (setL_blockstart x l).
Proof. intros g m l x H. apply (HVl_same g m l); try reflexivity. exact H. Qed.

Lemma HVl_hw : forall g m l x, HVl g m l -> HVl g m (setL_highwater x l).
Proof. intros g m l x H. apply (HVl_same g m l); try reflexivity. exact H. Qed.

Lemma wu_full_h : forall g used s, used <> 0 -> dg_w_size g <= used ->
  ls_insert (d_ls (dst_win_update g used s)) = dg_w_size g /\ ts_matches (d_ts (dst_win_update g used s)) = 2.
Proof.
  intros g used s H0 Hle. unfold dst_win_update. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_le _ _) Hle). split; reflexivity.
Qed.

Definition icl (g : DeflGeom) (l : LSt) : Z :=
  if ls_strstart l - dg_w_size g <? ls_insert l then ls_strstart l - dg_w_size g else ls_insert l.

Lemma wu_slide_h : forall g used s, used <> 0 -> used < dg_w_size g ->
  ls_windowsize (d_ls s) - ls_strstart (d_ls s) <= used ->
  ls_insert (d_ls (dst_win_update g used s)) = icl g (d_ls s) + zmin used (dg_w_size g - icl g (d_ls s))
  /\ ts_matches (d_ts (dst_win_update g used s))
     = (if ts_matches (d_ts s) <? 2 then ts_matches (d_ts s) + 1 else ts_matches (d_ts s)).
Proof.
  intros g used s H0 Hlt Hsl. unfold dst_win_update, icl. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_gt _ _) Hlt), (proj2 (Z.leb_le _ _) Hsl). cbn [andb].
  cbn [d_ls d_ts setD_ls setD_ts ls_insert ls_strstart ls_window setL_strstart setL_window setL_insert
       setL_blockstart ts_matches set_matches].
  destruct (ls_strstart (d_ls s) - dg_w_size g <? ls_insert (d_ls s)); destruct (ts_matches (d_ts s) <? 2);
    cbn [ls_insert ls_strstart setL_insert setL_strstart setL_window ts_matches set_matches d_ts setD_ts];
    split; reflexivity.
Qed.

Lemma wu_plain_h : forall g used s, used <> 0 -> used < dg_w_size g ->
  used < ls_windowsize (d_ls s) - ls_strstart (d_ls s) ->
  ls_insert (d_ls (dst_win_update g used s)) = ls_insert (d_ls s) + zmin used (dg_w_size g - ls_insert (d_ls s))
  /\ ts_matches (d_ts (dst_win_update g used s)) = ts_matches (d_ts s).
Proof.
  intros g used s H0 Hlt Hsl. unfold dst_win_update. cbv zeta.
  rewrite (proj2 (Z.eqb_neq used 0) H0), (proj2 (Z.leb_gt _ _) Hlt), (proj2 (Z.leb_gt _ _) Hsl). cbn [andb].
  split; reflexivity.
Qed.

(** ** 2. The hash invariant through the update *)

(* D3 (b) (g-residue): at any GeomOk2 geometry (was GeomOk2 g 15 15) *)
Lemma HVl_wu : forall g wb hb used s,
  GeomOk2 g wb hb -> ls_windowsize (d_ls s) = 2 * dg_w_size g -> ls_lookahead (d_ls s) = 0 ->
  0 <= ls_strstart (d_ls s) <= ls_windowsize (d_ls s) -> 0 <= used ->
  0 <= ts_matches (d_ts s) <= 2 ->
  HVl g (ts_matches (d_ts s)) (d_ls s) ->
  HVl g (ts_matches (d_ts (dst_win_update g used s))) (d_ls (dst_win_update g used s))
  /\ 0 <= ts_matches (d_ts (dst_win_update g used s)) <= 2.
Proof.
  intros g wb hb used s Hg Hwsz Hla Hss Hu Hm H.
  pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)) as Hws.
  assert (Hpd : 0 <= ls_insert (d_ls s) <= ls_strstart (d_ls s)) by (destruct H as (? & _ & Hp & _); exact Hp).
  destruct (wu_keep g used s) as (Kp & Kh & Ki & _ & _ & _ & Kw & _).
  destruct (win_update_frame g used s) as (_ & _ & _ & _ & _ & Kla).
  destruct (Z.eqb_spec used 0) as [U0|U0].
  { rewrite U0, (wu_zero g s). split; [exact H | exact Hm]. }
  destruct (Z.le_gt_cases (dg_w_size g) used) as [Hf|Hnf].
  - destruct (wu_full g used s U0 Hf) as (W1 & W2 & W3 & W4 & W5).
    destruct (wu_full_h g used s U0 Hf) as (I1 & M1).
    rewrite M1. split; [|lia].
    apply HVl_clear; [lia | lia | rewrite Kla; exact Hla | rewrite I1, W2; lia].
  - destruct (Z.le_gt_cases (ls_windowsize (d_ls s) - ls_strstart (d_ls s)) used) as [Hsl|Hns].
    + (* slide, then append *)
      destruct (wu_slide g used s U0 Hnf Hsl) as (W1 & W2 & W3 & W4 & W5).
      destruct (wu_slide_h g used s U0 Hnf Hsl) as (I1 & M1).
      set (ss2 := ls_strstart (d_ls s) - dg_w_size g) in *.
      assert (Hss2 : 0 < ss2) by (unfold ss2; lia).
      assert (Hic : 0 <= icl g (d_ls s) <= ss2 /\ icl g (d_ls s) <= ls_insert (d_ls s))
        by (unfold icl; fold ss2; destruct (Z.ltb_spec ss2 (ls_insert (d_ls s))); lia).
      rewrite M1.
      destruct (Z.ltb_spec (ts_matches (d_ts s)) 2) as [Hm2|Hm2]; [|split; [|lia]].
      2:{ apply HVl_clear; [lia | lia | rewrite Kla; exact Hla | rewrite I1, W2, zmin_min; lia]. }
      destruct (Z.eq_dec (ts_matches (d_ts s)) 0) as [Em0|Em1].
      2:{ split; [|lia]. apply HVl_clear; [lia | lia | rewrite Kla; exact Hla | rewrite I1, W2, zmin_min; lia]. }
      split; [|lia]. rewrite Em0. rewrite Em0 in H. cbn [Z.add].
      (* the slid state, before the append *)
      set (la := setL_insert (icl g (d_ls s))
                   (setL_strstart ss2 (setL_window (win_move 0 (dg_w_size g) ss2 (ls_window (d_ls s))) (d_ls s)))).
      assert (Hla1 : HVl g 1 la).
      { apply (HVl_slide0 g wb hb (d_ls s) la Hg Hla); unfold la; cbn [ls_window ls_prev ls_head ls_strstart
          ls_lookahead ls_insert setL_insert setL_strstart setL_window]; first [reflexivity | lia | exact H]. }
      apply (HVl_append g wb hb 1 la); [exact Hg | | | | | | | | | exact Hla1]; unfold la;
        cbn [ls_window ls_prev ls_head ls_strstart ls_lookahead ls_insert setL_insert setL_strstart setL_window];
        rewrite ?Kp, ?Kh, ?Kla, ?W2, ?W1, ?I1, ?zmin_min.
      * reflexivity.
      * reflexivity.
      * exact Hla.
      * exact Hla.
      * lia.
      * apply blit_below.
      * lia.
      * lia.
    + (* append in place *)
      destruct (wu_plain g used s U0 Hnf Hns) as (W1 & W2 & W3 & W4 & W5).
      destruct (wu_plain_h g used s U0 Hnf Hns) as (I1 & M1).
      rewrite M1. split; [|exact Hm].
      apply (HVl_append g wb hb _ (d_ls s)); [exact Hg | | | | | | | | | exact H];
        rewrite ?Kp, ?Kh, ?Kla, ?W2, ?W1, ?I1, ?zmin_min.
      * reflexivity.
      * reflexivity.
      * exact Hla.
      * exact Hla.
      * lia.
      * apply blit_below.
      * lia.
      * lia.
Qed.

(** ** 3. The call's blocks after the update, as tiles *)

Lemma tile_after : forall (D0 c : list Z) its0 blks p0 q,
  ItTile D0 its0 0 p0 -> Forall st_blk_ok blks -> 0 <= p0 <= zlen D0 -> 0 <= q <= zlen (D0 ++ c) ->
  firstn (Z.to_nat p0) D0 ++ concat blks = firstn (Z.to_nat q) (D0 ++ c) ->
  ItTile (D0 ++ c) (its0 ++ map SStoredD blks) 0 q.
Proof.
  intros D0 c its0 blks p0 q HT Hok Hp Hq E.
  assert (Ep0 : firstn (Z.to_nat p0) (D0 ++ c) = firstn (Z.to_nat p0) D0)
    by (apply firstn_app_stable; unfold zlen in Hp; lia).
  assert (Hl : q = p0 + zlen (concat blks)).
  { assert (L := f_equal (@length Z) E). rewrite length_app, !length_firstn in L. unfold zlen in *. lia. }
  apply (ittile_app (D0 ++ c) its0 (map SStoredD blks) 0 p0 q); [apply ittile_ext; exact HT|].
  rewrite Hl. apply tile_blks; [unfold zlen in *; rewrite length_app in *; lia | exact Hok |].
  rewrite Ep0, <- Hl. exact E.
Qed.

(** ** 4. The update *)

Theorem win_update_l2 : forall wbits fed t0 hdr its0 slid Ins blks t1 used,
  m2_open0_w wbits t0 fed hdr its0 slid Ins ->
  dl2_inv wbits fed (d_strm t0) t0 hdr its0 (slid + ls_blockstart (d_ls t0)) slid blks t1 ->
  used = zlen (zs_in (d_strm t0)) - zlen (zs_in (d_strm t1)) ->
  (* D3 (b) (g-residue): the copy loop added no bits to the writer (M2L0Loop.dst_loop_valid) *)
  bw_valid (ts_bw (d_ts t1)) <= bw_valid (ts_bw (d_ts t0)) ->
  m2_open0 wbits (dst_highwater (dst_win_update (d_cfg t0) used t1)) fed
  /\ bw_out (ts_bw (d_ts (dst_highwater (dst_win_update (d_cfg t0) used t1)))) = [].
Proof.
  intros wbits fed t0 hdr its0 slid Ins blks t1 used Hw0 Hi Hused Hbv1.
  destruct Hw0 as (Hh0 & Hst0 & Hwr0 & Hev0 & H00 & HC0 & HT0 & HD0 & HP0 & Hbs0 & Hla0 & Hfed0 & Hcfg0 & Hv0 & Hsnap0
                   & Hao0 & Hm0 & Hbv0).
  set (g := d_cfg t0) in *.
  assert (L0 : dg_level g = 0) by exact (cfg0_level _ Hcfg0).
  destruct (dsv_parts _ _ _ _ _ L0 HD0) as (_ & _ & _ & _ & Hch0 & _).
  pose proof (HVl_of_HV t0 Ins L0 Hch0 HP0) as HV0.
  destruct Hi as [Hh Hst Hwr Hcfg Hout Hq Hv Hok Hwin Hcp Hp0 Hbs Hla Htin Hdb Hib Hck Hfed Hao Hls Hts Hmt Hcf].
  destruct Hcp as (copied & Hdn & Hcat & Hcpd).
  assert (Hcin : copied ++ zs_in (d_strm t1) = zs_in (d_strm t0)).
  { apply (app_inv_head (zs_done (d_strm t0))). rewrite app_assoc, <- Hdn, Hfed, Hfed0. reflexivity. }
  assert (Hu : used = zlen copied) by (rewrite Hused, <- Hcin, zlen_app0; lia).
  pose proof (zlen_nonneg0 copied) as Hcn. pose proof (zlen_nonneg0 (zs_done (d_strm t0))) as Hd0n.
  (* D3 (b) (g-residue): the call's geometry [g] at any level-0 geometry (was w_size 32768) *)
  assert (Hwg : dg_w_size (d_cfg t1) = dg_w_size g) by (rewrite Hcf; reflexivity).
  pose proof (cfg0_ws_rng _ Hcfg0) as Hwrg.
  destruct (proj1 Hcfg0) as (hb0 & G0).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_slid _ _ _ _ Hwin) as Hslid. pose proof (wi_ss _ _ _ _ Hwin) as Hss.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz. pose proof (wi_win _ _ _ _ Hwin) as Hww.
  pose proof (wi_bytes _ _ _ _ Hwin) as Hb0.
  rewrite Hla in Hroom, Hdn0, Hww. rewrite Z.add_0_r in Hroom, Hdn0.
  (* the hash invariant at the loop's end: the loop moved only block_start *)
  assert (HV1 : HVl g (ts_matches (d_ts t1)) (d_ls t1)).
  { rewrite Hmt. rewrite Hls. apply HVl_bs. exact HV0. }
  assert (Hm1 : 0 <= ts_matches (d_ts t1) <= 2) by (rewrite Hmt; exact Hm0).
  destruct (HVl_wu g _ _ used t1 G0 ltac:(rewrite Hwsz, Hwg; reflexivity) Hla ltac:(lia) ltac:(lia) Hm1 HV1)
    as (HV2 & Hm2).
  destruct (win_update_frame g used t1) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (wu_keep g used t1) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
  pose proof (wu_ts g used t1) as Kts.
  set (t2 := dst_win_update g used t1) in *.
  destruct (highwater_frame t2) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  pose proof (hw_ls t2) as Bls.
  set (t3 := dst_highwater t2) in *.
  assert (HV3 : HVl g (ts_matches (d_ts t3)) (d_ls t3)) by (rewrite B2, Bls; apply HVl_hw; exact HV2).
  assert (Hdn3 : zs_done (d_strm t3) = zs_done (d_strm t0) ++ copied) by (rewrite B1, A1; exact Hdn).
  split; [|rewrite B2, A2; exact Hq].
  assert (Cf3 : d_cfg t3 = g) by (rewrite B3, A3; exact Hcf).
  assert (L3 : dg_level (d_cfg t3) = 0) by (rewrite Cf3; exact L0).
  (* the common fields *)
  assert (Hcommon : forall slid',
    WinInv g slid' (d_ls t3) (d_strm t3) ->
    firstn (Z.to_nat (slid + ls_blockstart (d_ls t0))) (zs_done (d_strm t0)) ++ concat blks
      = firstn (Z.to_nat (slid' + ls_blockstart (d_ls t3))) (zs_done (d_strm t3)) ->
    0 <= ls_blockstart (d_ls t3) <= ls_strstart (d_ls t3) ->
    slid' + ls_blockstart (d_ls t3) <= zlen (zs_done (d_strm t3)) ->
    m2_open0 wbits t3 fed).
  { intros slid' W C Bs Bq.
    rewrite <- Cf3 in HV3.
    destruct (HV_of_HVl t3 L3 HV3) as (Ins' & Hch3 & Hp3).
    exists hdr, (its0 ++ map SStoredD blks), slid', Ins'.
    split; [exact Hh|]. split; [rewrite B4, A4; exact Hst|]. split; [rewrite B5, A5; exact Hwr|].
    split; [rewrite item_evs_app, item_evs_sd, app_nil_r, Cf3, Hdn3; apply m1_evs_ok_append; exact Hev0|].
    split; [rewrite item_evs_app, item_evs_sd, app_nil_r; exact H00|].
    split; [rewrite B1, A1, B2, A2; exact Hout|].
    split.
    { rewrite Hdn3. rewrite Hdn3 in C, Bq. apply (tile_after _ _ its0 blks (slid + ls_blockstart (d_ls t0)));
        [exact HT0 | exact Hok | | | exact C].
      - lia.
      - pose proof (wi_slid _ _ _ _ W). lia. }
    split.
    { rewrite Cf3. apply (dsv_rebuild g (m1_wrap wbits) slid Ins slid' Ins' t0 t3 L0 HD0 Cf3).
      - rewrite B5, A5. exact Hwr.
      - exact W.
      - rewrite B1, A1. exact Hck.
      - rewrite Cf3 in Hch3. exact Hch3.
      - rewrite B2. exact (ts_same_trans _ _ _ Hts Kts).
      - rewrite Bls. cbn [ls_matchavail setL_highwater]. rewrite K4, Hls. reflexivity.
      - rewrite Bls. cbn [ls_matchlen setL_highwater]. rewrite K5, Hls. reflexivity.
      - rewrite Bls. cbn [ls_prevlen setL_highwater]. rewrite K6, Hls. reflexivity. }
    split; [exact Hp3|]. split; [exact Bs|]. split; [rewrite B6, A6; exact Hla|].
    split; [rewrite B1, A1; exact Hfed|]. split; [rewrite Cf3; exact Hcfg0|].
    split; [rewrite B2, A2; exact Hv|].
    split; [rewrite B2; exact (dfsnap_same _ _ Hsnap0 (ts_same_trans _ _ _ Hts Kts))|].
    split; [rewrite B1, A1; exact Hao|]. split; [rewrite B2; exact Hm2|].
    rewrite B2, A2, Cf3. destruct Hbv0 as [Hyb | Hyb]; [left; lia | right; exact Hyb]. }
  assert (Hst3 : zs_totalin (d_strm t3) = zlen (zs_done (d_strm t3))) by (rewrite B1, A1; exact Htin).
  assert (Hdb3 : Forall (fun b => 0 <= b < 256) (zs_done (d_strm t3))) by (rewrite B1, A1; exact Hdb).
  assert (Hib3 : Forall (fun b => 0 <= b < 256) (zs_in (d_strm t3))) by (rewrite B1, A1; exact Hib).
  assert (Cf31 : d_cfg t3 = d_cfg t1) by (rewrite B3, A3; reflexivity).
  destruct (Z.eqb_spec used 0) as [U0|U0].
  - (* nothing copied: the window is the loop entry's *)
    assert (Hc0 : copied = []) by (apply zlen_nil0; lia).
    subst copied. rewrite app_nil_r in Hdn, Hdn3, Hcat.
    assert (Et2 : t2 = t1) by (unfold t2; rewrite U0; reflexivity).
    apply (Hcommon slid).
    + rewrite <- Cf3, Cf31. constructor.
      * rewrite B8, Et2. exact Hss.
      * rewrite B6, A6, Hla. lia.
      * rewrite B8, B6, B10, Et2, Hla. lia.
      * rewrite B10, Et2. exact (wi_wsize _ _ _ _ Hwin).
      * exact Hslid.
      * rewrite Hdn3, B6, B8, Et2, Hla. lia.
      * exact Hst3.
      * exact Hdb3.
      * exact Hib3.
      * intros i Hi. rewrite B7, Et2, Hdn3. rewrite B8, B6, Et2, Hla in Hi. apply Hww. lia.
    + rewrite B9, Et2, Hdn3. exact Hcat.
    + rewrite B9, B8, Et2. exact Hbs.
    + rewrite B9, Et2, Hdn3. unfold zlen in Hdn0 |- *. lia.
  - assert (Hcne : copied <> []) by (intros E; subst copied; change (zlen (@nil Z)) with 0 in Hu; lia).
    assert (Ebs : ls_blockstart (d_ls t1) = ls_strstart (d_ls t1)) by (destruct Hcpd as [E|E]; [contradiction | exact E]).
    assert (Hall : firstn (Z.to_nat (slid + ls_blockstart (d_ls t0))) (zs_done (d_strm t0)) ++ concat blks
                   = zs_done (d_strm t0) ++ copied).
    { rewrite Hcat, Ebs, firstn_all2; [reflexivity|]. unfold zlen in Hdn0. lia. }
    assert (Hzd : zlen (zs_done (d_strm t3)) = slid + ls_strstart (d_ls t1) + used)
      by (rewrite Hdn3, zlen_app0, Hu; lia).
    destruct (Z.le_gt_cases (dg_w_size g) used) as [Hge|Hlt].
    + (* the whole window from the copied bytes *)
      destruct (wu_full g used t1 U0 ltac:(lia)) as (W1 & W2 & W3 & W4 & W5).
      fold t2 in W1, W2, W3, W4, W5.
      apply (Hcommon (zlen (zs_done (d_strm t3)) - dg_w_size g)).
      * rewrite <- Cf3, Cf31. constructor.
        -- rewrite B8, W2. lia.
        -- rewrite B6, W4, Hla. lia.
        -- rewrite B8, B6, B10, W2, W4, W5, Hla, Hwsz. lia.
        -- rewrite B10, W5. exact Hwsz.
        -- lia.
        -- rewrite B8, B6, W2, W4, Hla. lia.
        -- exact Hst3.
        -- exact Hdb3.
        -- exact Hib3.
        -- intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3, Hdn.
           assert (Hz2 : dg_w_size g <= zlen (zs_done (d_strm t0) ++ copied)) by (rewrite <- Hdn3; lia).
           unfold win_blit. rewrite zlen_lastn by lia.
           destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (0 + dg_w_size g)); [|lia]. cbn [andb].
           unfold zlist. rewrite Z.sub_0_r. rewrite nth_lastn by lia. f_equal; lia.
      * rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
        unfold zlen in Hzd |- *. lia.
      * rewrite B9, B8, W3, W2. lia.
      * rewrite B9, W3. lia.
    + destruct (Z.le_gt_cases (ls_windowsize (d_ls t1) - ls_strstart (d_ls t1)) used) as [Hsl|Hns].
      * (* slide, then append *)
        destruct (wu_slide g used t1 U0 ltac:(lia) Hsl) as (W1 & W2 & W3 & W4 & W5).
        fold t2 in W1, W2, W3, W4, W5.
        apply (Hcommon (slid + dg_w_size g)).
        -- rewrite <- Cf3, Cf31. constructor.
           ++ rewrite B8, W2. lia.
           ++ rewrite B6, W4, Hla. lia.
           ++ rewrite B8, B6, B10, W2, W4, W5, Hla. lia.
           ++ rewrite B10, W5. exact Hwsz.
           ++ lia.
           ++ rewrite B8, B6, W2, W4, Hla. lia.
           ++ exact Hst3.
           ++ exact Hdb3.
           ++ exact Hib3.
           ++ intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3.
              unfold win_blit, win_move.
              rewrite Hdn, zlen_lastn by (rewrite zlen_app0, Hu; pose proof (zlen_nonneg0 (zs_done (d_strm t0))); lia).
              destruct (Z.leb_spec (ls_strstart (d_ls t1) - dg_w_size g) i) as [Hi1|Hi1]; cbn [andb].
              ** destruct (Z.ltb_spec i (ls_strstart (d_ls t1) - dg_w_size g + used)); [|lia]. cbn [andb].
                 unfold zlist.
                 rewrite nth_lastn by (rewrite ?zlen_app0, ?Hu; pose proof (zlen_nonneg0 (zs_done (d_strm t0))); lia).
                 rewrite zlen_app0, <- Hu.
                 replace (Z.to_nat (zlen (zs_done (d_strm t0)) + used - used + (i - (ls_strstart (d_ls t1) - dg_w_size g))))
                   with (Z.to_nat (slid + dg_w_size (d_cfg t1) + i)) by lia.
                 reflexivity.
              ** destruct (Z.leb_spec 0 i); [|lia].
                 destruct (Z.ltb_spec i (0 + (ls_strstart (d_ls t1) - dg_w_size g))); [|lia]. cbn [andb].
                 rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). f_equal; lia.
        -- rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
           unfold zlen in Hzd |- *. lia.
        -- rewrite B9, B8, W3, W2. lia.
        -- rewrite B9, W3. lia.
      * (* append in place *)
        destruct (wu_plain g used t1 U0 ltac:(lia) Hns) as (W1 & W2 & W3 & W4 & W5).
        fold t2 in W1, W2, W3, W4, W5.
        apply (Hcommon slid).
        -- rewrite <- Cf3, Cf31. constructor.
           ++ rewrite B8, W2. lia.
           ++ rewrite B6, W4, Hla. lia.
           ++ rewrite B8, B6, B10, W2, W4, W5, Hla. lia.
           ++ rewrite B10, W5. exact Hwsz.
           ++ exact Hslid.
           ++ rewrite B8, B6, W2, W4, Hla. lia.
           ++ exact Hst3.
           ++ exact Hdb3.
           ++ exact Hib3.
           ++ intros i Hi. rewrite B8, B6, W2, W4, Hla in Hi. rewrite B7, W1, Hdn3.
              unfold win_blit.
              rewrite Hdn, zlen_lastn by (rewrite zlen_app0, Hu; pose proof (zlen_nonneg0 (zs_done (d_strm t0))); lia).
              destruct (Z.leb_spec (ls_strstart (d_ls t1)) i) as [Hi1|Hi1]; cbn [andb].
              ** destruct (Z.ltb_spec i (ls_strstart (d_ls t1) + used)); [|lia]. cbn [andb].
                 unfold zlist.
                 rewrite nth_lastn by (rewrite ?zlen_app0, ?Hu; pose proof (zlen_nonneg0 (zs_done (d_strm t0))); lia).
                 rewrite zlen_app0, <- Hu.
                 replace (Z.to_nat (zlen (zs_done (d_strm t0)) + used - used + (i - ls_strstart (d_ls t1))))
                   with (Z.to_nat (slid + i)) by lia.
                 reflexivity.
              ** rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). reflexivity.
        -- rewrite B9, W3, Hall, <- Hdn3. rewrite firstn_all2; [reflexivity|].
           unfold zlen in Hzd |- *. lia.
        -- rewrite B9, B8, W3, W2. lia.
        -- rewrite B9, W3. lia.
Qed.
