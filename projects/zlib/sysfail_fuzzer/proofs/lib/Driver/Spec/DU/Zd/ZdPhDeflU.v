(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep
  DeflateInv RefDeflateRel RefDeflateHdr5 DeflateDeq DeflateDeqLz DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU ZdDeqBaseU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdLvKeepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqDeflateU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqDeflate2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG7U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG10U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHzDefl0bU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdHzNewU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdPhCoreU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdPhHzU.
Import ListNotations.
Local Open Scope Z_scope.

 
 

Lemma wp_level : forall s t, ZdDeqDeflateU.wproj t = ZdDeqDeflateU.wproj s -> ds_level t = ds_level s.
Proof.
  intros s t E. unfold ZdDeqDeflateU.wproj in E.
  injection E as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins. exact Wlv.
Qed.

Lemma gm_fst : forall gzh s zc f,
  fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

 
Lemma hn_geom' : forall s,
  ds_w_size (ZdDeflInvGU.hn s) = ds_w_size s /\ ds_hash_size (ZdDeflInvGU.hn s) = ds_hash_size s
  /\ ds_matches (ZdDeflInvGU.hn s) = ds_matches s /\ arr_len (ds_head (ZdDeflInvGU.hn s)) = arr_len (ds_head s).
Proof.
  intros s. unfold ZdDeflInvGU.hn, ZdDeflInvGU.hs. destruct (ZdDeflInvGU.hz s); unfold ZdDeflInvGU.zb, ZdDeflInvGU.sg;
    destruct s; repeat split.
Qed.

 
Lemma level_core_gk : forall ws hs PBL ILEN OCAP tot0 flush gzh s, 512 <= PBL ->
  ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
  ds_level (fst (deflate_core_g gzh s flush)) = ds_level s.
Proof.
  intros ws hs PBL ILEN OCAP tot0 flush gzh s HP BY Hs G W. rewrite ZdDeqEarlyU.deflate_core_g_front.
  pose proof (ZdDeflInvG10U.DIGc_front ws hs PBL ILEN OCAP tot0 HP gzh s flush BY Hs G W) as R.
  pose proof (ZdDeqDeflateU.wk_front gzh s flush) as QF.
  destruct (ZdDeqEarlyU.front_spec_g gzh s flush) as [a rc | t | t]; cbn [ZdDeflInvG10U.FRG] in R;
    cbn [ZdDeqDeflateU.fo_st] in QF; cbv beta iota.
  - cbn [fst]. exact (wp_level _ _ QF).
  - destruct R as (_ & _ & _ & _ & _ & BC).
    pose proof (ZdLvKeepU.lvk_deflate_blocks t flush) as X. rewrite (deflate_blocks_eq t flush), BC in X.
    assert (Lb : ds_level (fst (blocks_body t flush)) = ds_level t)
      by (unfold ZdLvKeepU.lvk in X; injection X; intros; assumption).
    destruct (blocks_body t flush) as [s2 [rc|]]; cbn [fst] in Lb |- *.
    + rewrite Lb. exact (wp_level _ _ QF).
    + rewrite (wp_level _ _ (ZdDeqDeflateU.wk_tail s2 flush)), Lb. exact (wp_level _ _ QF).
  - rewrite (wp_level _ _ (ZdDeqDeflateU.wk_tail t flush)). exact (wp_level _ _ QF).
Qed.

 
 
Theorem hz14_deflate_null : forall gzh ds1 ds2 zc f,
  DREL ds1 ds2 -> HZ14 ds1 ds2 -> 512 <= ds_lit_bufsize ds1 * 4 -> DOK ds1 zc f ->
  ds_gzhead ds1 = 0 -> ds_status ds1 <> EXTRA_STATE -> ds_status ds1 <> NAME_STATE -> ds_status ds1 <> COMMENT_STATE ->
  ds_status ds1 <> HCRC_STATE ->
  HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DR H HP DK G N1 N2 N3 N4.
  pose proof DK as (DW & ZC & HF & AD & DI0). pose proof DI0 as (C0 & I0).
  destruct (Z.eq_dec (ds_level ds1) 0) as [LV | LV].
  -  
    destruct (core_eqs _ _ _ DR) as (Lv & Mt & Hs & Ws & St).
    assert (M0 : 0 <= ds_matches ds1).
    { pose proof (di_matches _ _ _ _ I0) as Mz.
      assert (Ez : ds_matches (zin ds1) = ds_matches ds1) by (destruct ds1; reflexivity). lia. }
    assert (HL0 : arr_len (ds_head ds1) = ds_hash_size ds1) by exact (cf_hl _ C0).
    assert (HL2 : arr_len (ds_head ds2) = ds_hash_size ds2).
    { pose proof DR as (_ & _ & _ & (_ & _ & Hh & _) & _). rewrite Hh, HL0. congruence. }
    assert (L2 : ds_level ds2 = 0) by congruence.
    assert (M2 : 0 <= ds_matches ds2) by lia.
    assert (Hws : 0 < ds_w_size ds1)
      by (rewrite (cf_wsize _ C0); apply Z.pow_pos_nonneg; pose proof (cf_wbits _ C0); lia).
    exact (ZdHzDefl0bU.HZ14_deflate0 gzh ds1 ds2 zc f H LV L2 Hws M0 M2 HL0 HL2).
  -  
    rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds1 zc f G N1 N2 N3 N4), ZdDeqDeflate2U.deflate_m_fst.
    pose proof (DeflInvCore.dcore_entry (ds_w_size ds1) (ds_hash_size ds1) (ds_lit_bufsize ds1 * 4)
                  (zlength (zc_input zc)) (zc_avail_out zc) (zs_total_out (zc_strm zc)) ds1 zc DI0 ZC AD
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
    set (s0 := set_strm ds1 (cstrm_of_call zc)) in *.
    assert (L0' : ds_level s0 <> 0) by exact LV.
    assert (H0 : HZ14 s0 ds2) by (apply (HZ14_by ds1 ds2); [exact H | reflexivity | reflexivity]).
    exact (hz14_core0 _ _ _ _ _ _ f s0 ds2 _ HP HF D L0' H0).
Qed.

 
 
Theorem hz14_deflate_gz : forall gzh ds1 ds2 zc f,
  DREL ds1 ds2 -> HZ14 ds1 ds2 -> 512 <= ds_lit_bufsize ds1 * 4 -> ZdDeflInvGU.DIG ds1 -> ds_gzhead ds1 <> 0 ->
  (ds_status ds1 <> FINISH_STATE -> ds_wrap ds1 = 2) -> zcall_ok zc ->
  DeflInvCore.DADLER2 (ds_wrap ds1) (zs_adler (zc_strm zc)) ->
  ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DR H HP DG G W ZC AD BY.
  destruct (Z.eq_dec (ds_level ds1) 0) as [LV | LV].
  -  
    pose proof DG as (DI0 & _). pose proof DI0 as (C0 & I0).
    pose proof (hn_geom' ds1) as (Gw & Gh & Gm & Ghl).
    destruct (core_eqs _ _ _ DR) as (Lv & Mt & Hs & Ws & St).
    assert (M0 : 0 <= ds_matches ds1).
    { pose proof (di_matches _ _ _ _ I0) as Mz.
      assert (Ez : ds_matches (zin (ZdDeflInvGU.hn ds1)) = ds_matches ds1)
        by (rewrite <- Gm; destruct (ZdDeflInvGU.hn ds1); reflexivity).
      lia. }
    assert (HL0 : arr_len (ds_head ds1) = ds_hash_size ds1) by (rewrite <- Ghl, <- Gh; exact (cf_hl _ C0)).
    assert (HL2 : arr_len (ds_head ds2) = ds_hash_size ds2).
    { pose proof DR as (_ & _ & _ & (_ & _ & Hh & _) & _). rewrite Hh, HL0. congruence. }
    assert (L2 : ds_level ds2 = 0) by congruence.
    assert (M2 : 0 <= ds_matches ds2) by lia.
    assert (Hws : 0 < ds_w_size ds1)
      by (rewrite <- Gw, (cf_wsize _ C0); apply Z.pow_pos_nonneg; pose proof (cf_wbits _ C0); lia).
    exact (ZdHzDefl0bU.HZ14_deflate0 gzh ds1 ds2 zc f H LV L2 Hws M0 M2 HL0 HL2).
  -  
    rewrite (gm_fst gzh ds1 zc f).
    pose proof (ZdDeflInvG12U.DIG_entry ds1 zc DG ZC AD) as Hc.
    set (s0 := set_strm ds1 (cstrm_of_call zc)) in *.
    assert (G0 : ds_gzhead s0 <> 0) by exact G.
    assert (W0 : ds_status s0 <> FINISH_STATE -> ds_wrap s0 = 2) by exact W.
    assert (L0' : ds_level s0 <> 0) by exact LV.
    assert (H0 : HZ14 s0 ds2) by (apply (HZ14_by ds1 ds2); [exact H | reflexivity | reflexivity]).
    exact (hz14_coreG _ _ _ _ _ _ f gzh s0 ds2 _ HP BY Hc G0 W0 L0'
             (level_core_gk _ _ _ _ _ _ f gzh s0 HP BY Hc G0 W0) H0).
Qed.
