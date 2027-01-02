(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_frame Zp_slow_kit Zp_ukit Z_tr_rod
  Zgp_defl_iface Zg_fast_fe Zgp_hr_fe Zgp_defl_iface2 Zgp_defl_iface3 Zgp_slow_frame Zgp_fast_model Zgp_fast_kit Zgp_huff_model Zgp_huff_kit Zgp_huff
  Zgp_rle_model Zgp_rle_kit Zgp_rle_fill Zgp_rle_run0 Zgp_rle_scan Zgp_rle_dist Zgp_rle_lit Zgp_rle_fbA Zgp_rle_fbB Zgp_rle_fbC Zgp_rle_tail.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RLEG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation RKq := (RK L flush rest0 lo r fj F fc me).
Local Notation RKr := (RKret L flush rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTr : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof using. intros s [H]. exact H. Qed.

Lemma rle_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> RKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> RKq Q Z_RLE_HEAD (flush_block_only X7 0)) ->
  RKa0 L flush rest0 lo r fj F fc me Q Z_RLE_FBA X7.
Proof using HTFB HTFBLK CTX.
  intros Q X7 C FOK FE RM K0 K1. pose proof (SCFGg_fbo _ _ _ C FOK) as CF.
  unfold RKa0. intros until m'. intros SI.
  eapply (rle_fbA L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q X7); [exact SI| exact FOK| exact FE| exact (g_lbs _ _ C)| exact (g_ws _ _ C)| exact (g_aout _ _ C)| exact (room_OUTr _ RM)|].
  apply (rle_aexit L flush inp rest0 lo r fj F fc me CTX Q); [exact (g_aout _ _ CF)| exact K0| exact K1].
Qed.

Lemma rle_tally_litg : forall (Q : machine_state -> Prop) (X2 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X2 -> rl_tally_ok fb_safe X2 -> rtally_fe X2 -> ds_match_length X2 < 3 ->
  ROOM (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2)))) ->
  (snd (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))) = LCont -> RKq Q Z_RLE_HEAD (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))))) ->
  (forall bs, snd (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))) = LRet bs -> RKr Q (bs_code bs) (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))))) ->
  RK L flush rest0 lo r fj F fc me Q Z_RLE_LIT0 X2.
Proof using HTFB HTFBLK CTX.
  intros Q X2 C (DOK2 & LA1 & SL & _ & _ & SN0 & SN3 & SE & WB & LFC & _ & FOK) FE2 ML RM KC KR. unfold rtally_fe in FE2.
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  rewrite (rl_tally_lit_eq X2 ML) in RM, KC, KR, FOK, FE2. rewrite ?fst_prf in RM, KC, KR, FOK, FE2. rewrite ?snd_prf in RM, KC, KR, FOK, FE2.
  set (X7 := tlit1 X2) in *.
  assert (C7 : SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X7) by (apply (SCFGg_SF _ _ _ (SF_tlit1 X2) C)).
  unfold RK. intros until m'. intros SI.
  eapply (rle_lit L flush inp rest0 lo r fj F fc me CTX Q X2);
    [ exact SI | exact (proj1 (ok_strstart _ DOK2)) | exact LA1 | rewrite <- Cws; exact SL | exact SN0 | rewrite <- Clbs; exact SN3 | exact SE
    | rewrite <- Cws; exact WB | exact LFC | exact Cws | exact Clbs | | ].
  - intros NE. replace (ds_sym_next X2 + 3 =? ds_sym_end X2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, fst_prf, snd_prf in KC. exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next X2 + 3 =? ds_sym_end X2) with true in RM, KC, KR, FOK, FE2 by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK eq_refl). apply fblk_ok_flush_ok in FOK. specialize (FE2 eq_refl).
    rewrite st_bflush_true'' in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
    apply rle_siteA; [exact C7| exact FOK| exact FE2| exact RM| |].
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact A0). exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma rle_tally_distg : forall (Q : machine_state -> Prop) (X2 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X2 -> rl_tally_ok fb_safe X2 -> rtally_fe X2 -> 3 <= ds_match_length X2 ->
  ROOM (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2)))) ->
  (snd (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))) = LCont -> RKq Q Z_RLE_HEAD (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))))) ->
  (forall bs, snd (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))) = LRet bs -> RKr Q (bs_code bs) (fst (st_bflush (fst (rl_tally X2)) (snd (rl_tally X2))))) ->
  RKdist L flush rest0 lo r fj F fc me Q X2.
Proof using HTFB HTFBLK CTX.
  intros Q X2 C (DOK2 & LA1 & SL & MLR & ML258 & SN0 & SN3 & SE & WB & LFC & DFC & FOK) FE2 ML RM KC KR. unfold rtally_fe in FE2.
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  rewrite (rl_tally_dist_eq X2 ML) in RM, KC, KR, FOK, FE2. rewrite ?fst_prf in RM, KC, KR, FOK, FE2. rewrite ?snd_prf in RM, KC, KR, FOK, FE2.
  set (X7 := rtd2 (rtd1 X2)) in *.
  assert (C7 : SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X7) by (apply (SCFGg_SF _ _ _ (SF_rtd X2) C)).
  apply (rle_dist L flush inp rest0 lo r fj F fc me CTX Q X2);
    [ exact ML | lia | change MAX_MATCH with 258 in ML258; exact ML258 | exact (proj1 (ok_strstart _ DOK2)) | rewrite <- Cws; exact SL
    | exact SN0 | rewrite <- Clbs; exact SN3 | exact SE | exact LFC | exact DFC | exact Cws | exact Clbs | | ].
  - intros NE. replace (ds_sym_next X2 + 3 =? ds_sym_end X2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, fst_prf, snd_prf in KC. exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next X2 + 3 =? ds_sym_end X2) with true in RM, KC, KR, FOK, FE2 by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK eq_refl). apply fblk_ok_flush_ok in FOK. specialize (FE2 eq_refl).
    rewrite st_bflush_true'' in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
    apply rle_siteA; [exact C7| exact FOK| exact FE2| exact RM| |].
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact A0). exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma rle_run_tallyg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X1 -> rl_run_ok X1 -> rl_tally_ok fb_safe (rl_run X1) -> rtally_fe (rl_run X1) ->
  ROOM (fst (st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1))))) ->
  (snd (st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1)))) = LCont ->
     RKq Q Z_RLE_HEAD (fst (st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1)))))) ->
  (forall bs, snd (st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1)))) = LRet bs ->
     RKr Q (bs_code bs) (fst (st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1)))))) ->
  (ds_lookahead X1 < 3 \/ ds_strstart X1 = 0 -> RK L flush rest0 lo r fj F fc me Q Z_RLE_LIT0 (set_match_length X1 0))
  /\ (3 <= ds_lookahead X1 -> 0 < ds_strstart X1 -> RKscan L flush rest0 lo r fj F fc me Q (set_match_length X1 0)).
Proof using HTFB HTFBLK CTX.
  intros Q X1 C (DOK1 & LA1 & SL & SCANOK & WB) TOK TFE RM KC KR.
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  rewrite rl_run_eq in TOK, TFE, RM, KC, KR.
  assert (CML : forall v, SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp (set_match_length X1 v)) by (intros v; apply (SCFGg_SF _ X1 (set_match_length X1 v)); [reflexivity| exact C]).
  split.
  -
    intros NR.
    assert (E0 : rl_ml X1 = 0).
    { unfold rl_ml. destruct NR as [NR|NR].
      - replace (MIN_MATCH <=? ds_lookahead X1) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia). reflexivity.
      - rewrite NR. replace (0 <? 0) with false by reflexivity. rewrite andb_false_r. reflexivity. }
    rewrite E0 in TOK, TFE, RM, KC, KR.
    apply rle_tally_litg; [apply CML| exact TOK| exact TFE| cbn [ds_match_length set_match_length]; lia| exact RM| exact KC| exact KR].
  -
    intros LA3 SS1.
    pose proof TOK as (DOK2 & _ & _ & _ & _ & SN0 & SN3 & _).
    cbn [ds_sym_next ds_lit_bufsize set_match_length] in SN0, SN3. pose proof (dlay_ranges3 L (sc_lay _ _ _ _ _ _ CTX)) as (Rws0 & Rhs0 & Rlb0).
    apply (rle_scan L flush inp rest0 lo r fj F fc me CTX Q (set_match_length X1 0));
      cbn [ds_lookahead ds_strstart ds_sym_next ds_window ds_w_size set_match_length].
    + rewrite <- Cws. pose proof (proj1 (ok_strstart _ DOK1)). lia.
    + exact SS1.
    + rewrite <- Cws. apply SCANOK; [unfold MIN_MATCH; lia| exact SS1].
    + rewrite Clbs in SN3. lia.
    + rewrite <- Cws. exact WB.
    + exact Cws.
    +
      intros EF.
      assert (E0 : rl_ml X1 = 0).
      { unfold rl_ml. rewrite EF. replace (MIN_MATCH <=? ds_lookahead X1) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
        replace (0 <? ds_strstart X1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      rewrite E0 in TOK, TFE, RM, KC, KR.
      apply rle_tally_litg; [apply CML| exact TOK| exact TFE| cbn [ds_match_length set_match_length]; lia| exact RM| exact KC| exact KR].
    +
      intros ET.
      assert (EML : rl_ml X1 = (if ds_lookahead X1 <? rl_len (ds_window X1) (ds_strstart X1) then ds_lookahead X1 else rl_len (ds_window X1) (ds_strstart X1))).
      { unfold rl_ml. rewrite ET. replace (MIN_MATCH <=? ds_lookahead X1) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
        replace (0 <? ds_strstart X1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      rewrite set_ml_set_ml'. rewrite <- EML.
      pose proof (rl_len_bound (ds_window X1) (ds_strstart X1)) as LB.
      apply rle_tally_distg; [apply CML| exact TOK| exact TFE| cbn [ds_match_length set_match_length]; rewrite EML; destruct (Z.ltb_spec (ds_lookahead X1) (rl_len (ds_window X1) (ds_strstart X1))); lia| exact RM| exact KC| exact KR].
Qed.

Lemma rle_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X -> rl_trip_ok fb_safe X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> rtrip_fe X flush -> ROOM (fst (rl_body X flush)) ->
  (snd (rl_body X flush) = LCont -> RKq Q Z_RLE_HEAD (fst (rl_body X flush))) ->
  (snd (rl_body X flush) = LBreak -> RKq Q Z_RLE_TAIL (fst (rl_body X flush))) ->
  (forall bs, snd (rl_body X flush) = LRet bs -> RKr Q (bs_code bs) (fst (rl_body X flush))) ->
  RKq Q Z_RLE_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  intros Q X C TOK RBS TFE RM KC KB KR. pose proof TOK as (DOKX & FW & HOK). unfold rtrip_fe in TFE.
  destruct (rfill_frameg inp X flush C (fun E => proj1 (FW E))) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap Cnraw Cwrng Cain Caout Ctie].
  apply (rle_fill L flush inp rest0 lo r fj F fc me CTX HFW Q X); [exact (ok_look _ DOKX) | | | exact HFL | exact Cwrap | exact Cain | exact Ctie | exact RBS | | | | ].
  -
    intros NF. assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill. replace (ds_lookahead X <=? MAX_MATCH) with false by (symmetry; apply Z.leb_gt; exact NF). reflexivity. }
    rewrite EF, fst_prf, snd_prf in HOK. destruct (HOK eq_refl) as ((DOK1 & _ & SL & _) & _). pose proof (proj1 (ok_strstart _ DOK1)). rewrite Cws in SL. lia.
  - intros LE. destruct (FW LE) as (W & _). rewrite Cws, Chs in W. exact W.
  -
    intros X1 EF.
    assert (ES : rl_body X flush = (X1, LRet need_more)) by (rewrite rl_body_eq2, EF; reflexivity).
    rewrite ES in KR. rewrite fst_prf, snd_prf in KR. exact (KR need_more eq_refl).
  -
    intros X1 EF.
    assert (ES : rl_body X flush = (X1, LBreak)) by (rewrite rl_body_eq2, EF; reflexivity).
    rewrite ES in KB. rewrite fst_prf, snd_prf in KB. exact (KB eq_refl).
  -
    intros X1 EF LE LA.
    assert (ES : rl_body X flush = st_bflush (fst (rl_tally (rl_run X1))) (snd (rl_tally (rl_run X1)))) by (rewrite rl_body_eq2, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, TFE. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE. destruct (HOK eq_refl) as [ROK TOK1].
    pose proof ROK as (DOK1 & _).
    destruct (rle_run_tallyg Q X1 CF1 ROK TOK1 (TFE eq_refl) RM KC KR) as [KLIT KSCAN].
    apply (rle_rung L flush inp rest0 lo r fj F fc me CTX Q X1); [exact (ok_strstart _ DOK1)| exact LA| exact KLIT| exact KSCAN].
  -
    intros EF LT.
    assert (ES : rl_body X flush = st_bflush (fst (rl_tally (rl_run X))) (snd (rl_tally (rl_run X)))) by (rewrite rl_body_eq2, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, TFE. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE. destruct (HOK eq_refl) as [ROK TOK1].
    pose proof ROK as (DOK1 & _ & SL & _). rewrite Cws in SL.
    destruct (rle_run_tallyg Q X CF1 ROK TOK1 (TFE eq_refl) RM KC KR) as [KLIT KSCAN].
    apply (rle_rung0 L flush inp rest0 lo r fj F fc me CTX Q X); [exact (ok_strstart _ DOK1)| change MAX_MATCH with 258 in LT; pose proof (proj1 (ok_strstart _ DOK1)); lia| |].
    + intros S0. apply KLIT. right. exact S0.
    + intros S1. apply KSCAN; [change MAX_MATCH with 258 in LT; lia| exact S1].
Qed.

Lemma rle_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X1 -> tail0_ok fb_safe X1 flush -> rtail_fe1 X1 flush -> ROOM (fst (rle_tailres X1 flush)) ->
  RKr Q (bs_code (snd (rle_tailres X1 flush))) (fst (rle_tailres X1 flush)) ->
  RKq Q Z_RLE_TAIL X1.
Proof using HFL HTFB HTFBLK CTX.
  intros Q X1 C TOK [FEB FEC] RM KR. unfold tail0_ok in TOK. cbv zeta in TOK. destruct TOK as (DOKT & FOK & FOKD).
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = dl_lb L /\ ds_w_size (set_insert X1 0) = dl_ws L /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (g_lbs _ _ CT)| split; [exact (g_ws _ _ CT)| exact (g_aout _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold rle_tailres in RM, KR.
  apply (rle_tail1 L flush inp rest0 lo r fj F fc me CTX Q X1); [exact HFL| |].
  -
    intros HF. specialize (FOK HF). apply fblk_ok_flush_ok in FOK. specialize (FEB HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eq'' in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    unfold RK. intros until m'. intros SI.
    eapply (rle_fbB L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact FEB| exact CT1| exact CT2| exact CT3| exact (room_OUTr _ RM)|].
    apply (rle_finB L flush inp rest0 lo r fj F fc me CTX Q); [| exact (g_wrng _ _ (SCFGg_fbo _ _ _ CT FOK)) | exact (g_nraw _ _ (SCFGg_fbo _ _ _ CT FOK)) |].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0); exact KR. }
    pose proof (fbo_avail_out (set_insert X1 0) 1 FOK CT1 CT3). lia.
  -
    intros NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply (rle_symC L flush rest0 lo r fj F fc me Q); [exact (ok_sn _ DOKT)| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite fst_prf, snd_prf in KR. exact KR.
    + intros S1. specialize (FOKD NF S1). apply fblk_ok_flush_ok in FOKD. specialize (FEC NF S1).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
      unfold RK. intros until m'. intros SI.
      eapply (rle_fbC L flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact FEC| exact CT1| exact CT2| exact CT3| exact (room_OUTr _ RM)|].
      apply (rle_finC L flush inp rest0 lo r fj F fc me CTX Q); [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_out (set_insert X1 0) 0 FOKD CT1 CT3). lia.
Qed.

Lemma rle_loopg : forall (f : nat) (X : deflate_state),
  SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp X -> rl_loop_ok fb_safe f X flush -> rtail_safe flush f X -> rbs_ok f X flush -> rloop_fe f X flush -> rtail_fe flush f X ->
  ROOM (fst (rle_res flush f X)) ->
  RKq (slow_post_gen r F fc L (fst (rle_res flush f X)) (bs_code (snd (rle_res flush f X))) inp rest0 lo me) Z_RLE_HEAD X.
Proof using HFL HTFB HTFBLK HFW CTX.
  induction f as [|f IH]; intros X C LOK TS RBSF LFE TFE RM; [destruct LOK|].
  rewrite rl_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_S in TS.
  rewrite rbs_ok_S in RBSF. destruct RBSF as [RBS RBSF]. rewrite rloop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite rtail_fe_S in TFE.
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM |- *.
  remember (snd (rl_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply rle_tripg; [exact C| exact TOK| exact RBS| exact TRFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply rle_tripg; [exact C| exact TOK| exact RBS| exact TRFE| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_rtailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply rle_tailallg; [exact C'| exact TS| exact TFE| exact RM|]. apply (rle_epi L flush inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf. rewrite fst_prf in RM.
    apply rle_tripg; [exact C| exact TOK| exact RBS| exact TRFE| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (rle_epi L flush inp rest0 lo r fj F fc me CTX).
Qed.
End RLEG.

Theorem deflate_rle_specg : fill_window_stmtg -> tr_flush_block_stmtE -> tr_flush_bits_stmt -> deflate_rle_stmtg.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_rle_stmtg.
  intros until m. intros DR DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WS HS LBS WRAP NRAW WRNG AIN RAO ROOM RBSF [LFE TFE] -> ->.
  unfold Z_DEFLATE_RLE.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (st_lay _ _ _ _ (proj2 DR)) as LAY.
  assert (CTX : slow_ctx L inp rest0 lo r m) by (constructor; unfold Z_SLOW_STACK; unfold Z_RLE_STACK in LO; assumption).
  destruct (rle_safe_open d flush SAFE) as (DW & LOK & TSAFE & _ & _).
  assert (C : SCFGg (dl_ws L) (dl_hs L) (dl_lb L) inp d) by (constructor; assumption).
  rewrite deflate_rle_res in ROOM.

  lay_open LAY. pose proof BEL as BEL0. below_open BEL0. pose proof IO as I0. io_open I0. unfold Z_RLE_STACK in LO.
  pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl (slow_W L rest0 lo r) m) as MU. unfold slow_W in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 128%nat STK.
  do 14 zs.
  zs. zstep. al8 (dl_As L). gF.
  do 13 zs.
  zs. zs.
  replace (wz (dl_As L + 2047 + 457)) with (wz (dl_As L + 2504)) by (f_equal; lia).
  rewrite ?(zb_lxor_ones (dl_As L + 212)) by lia.
  zs. zstep. rewrite ?(zb_lxor_ones (dl_As L + 2504)) by lia. rewrite ?(zb_lxor_ones (dl_As L + 2047 + 457)) by lia.
  replace (wz (18446744073709551615 - (dl_As L + 2047 + 457))) with (wz (18446744073709551615 - (dl_As L + 2504))) by (f_equal; lia).
  zs.
  name_mem mP.
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in FR end.
  assert (RM0 : Box (OUT (fst (rle_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : RINV L flush rest0 lo r fj m d mP).
  { split.
    { apply (DREP_agree m mP L d DR).
      - eapply ag_blocks_munch; [exact LAY| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (rle_loopg L flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE RBSF LFE TFE RM0). exact SI. }
  intros ms' P. unfold deflate_rle_post, deflate_bfn_post. rewrite deflate_rle_res. exact P.
Qed.
