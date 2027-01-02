(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Rl_topG — geometry unit (mmap-port's template r2) of live ZL2D6.Rl_top (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Rl_top unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Rl_top.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/Rl_top.v md5                                  onto rt292 *)
(** * GzDA.Rl_top: deflate_rle (       ), row 6

    [deflate_rle_specgG] proves [Rl_stmt.deflate_rle_stmtg] from the kit's fill_window, _tr_flush_block and
    _tr_flush_bits statements, as [Hf_top] does for deflate_huff: the prologue (a 128-byte frame with the
    _dist_code / _length_code addresses from the GOT and dyn_dtree's address below the saved registers), then the
    loop by induction on the fuel ([rle_loopgG] over [Rl_model.rle_res]), each trip by [rle_tripgG] (fill, the run
    scan, the literal or the distance-1 match, the flush site), the tail by [rle_tailallgG] and the epilogue
    [Rl_kit.rle_epiG]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_lit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_scanm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_distm.
(* 1.4 (                       ): the non-G walk files Hf_top / Rl_tail / Rl_fill / Rl_scan / Rl_match / Rl_fbA..C are no
   longer imported (the 1.4 base view does not build them; this file uses their G twins). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_topG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_tailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D6.Rl_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_scanG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_matchG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_fbAG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_fbBG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_fbCG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the scan only sets match_length *)
Lemma rl_scan_mlG : forall s, rl_scan s = set_match_length s (ds_match_length (rl_scan s)).
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.
Lemma rl_scan_laG : forall s, ds_lookahead (rl_scan s) = ds_lookahead s. Proof. intros s. rewrite (rl_scan_mlG s) at 1. reflexivity. Qed.
Lemma rl_scan_ssG : forall s, ds_strstart (rl_scan s) = ds_strstart s. Proof. intros s. rewrite (rl_scan_mlG s) at 1. reflexivity. Qed.

Lemma rl_tally_litG : forall s, ds_match_length s < MIN_MATCH -> rl_tally s = (tlit1 s, ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  intros s H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length s) with false by (symmetry; apply Z.leb_gt; exact H).
  apply tally_lit_eq.
Qed.

Section RLEG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.
Hypothesis HTFBLK : tr_flush_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation RKq := (RKG L WS HS LB flush rest0 lo r F fc me).
Local Notation RKr := (RKretG L WS HS LB rest0 lo r F fc me).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).

Lemma room_OUTrG : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma rle_siteAG : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgG inp WS HS LB X7 -> flush_ok X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> RKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> RKq Q Z_RLE_HEAD (flush_block_only X7 0)) ->
  RKAG L WS HS LB flush rest0 lo r F fc me Q X7.
Proof.
  intros Q X7 C FOK RM K0 K1. pose proof (SCFGgG_fbo _ _ _ _ _ _ C FOK) as CF.
  apply (rle_fbAG L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q X7); [exact FOK| exact (gg_aout _ _ _ _ _ C)| exact (room_OUTrG _ RM)|].
  apply rle_aexitG; [exact (gg_aout _ _ _ _ _ CF)| exact K0| exact K1].
Qed.

(** after the tally (literal or match) of state Z2 into T: back to the head, or the flush site *)
Lemma rle_after_tallyG : forall (Q : machine_state -> Prop) (Z2 T : deflate_state),
  SCFGgG inp WS HS LB T -> (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T 0) ->
  ROOM (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont -> RKq Q Z_RLE_HEAD (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall bs, snd (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs -> RKr Q (bs_code bs) (fst (st_bflush T (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKq Q Z_RLE_HEAD T) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKAG L WS HS LB flush rest0 lo r F fc me Q T).
Proof.
  intros Q Z2 T CT FOK RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    exact (KC eq_refl).
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). rewrite hf_bflush_trueG in RM, KC, KR. rewrite hf_fstG in RM, KC, KR. rewrite hf_sndG in KC, KR.
    apply rle_siteAG; [exact CT| exact FOK| exact RM| |].
    + intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
    + intros A0. replace (cs_avail_out (ds_strm (flush_block_only T 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      exact (KC eq_refl).
Qed.

Lemma rle_tripgG : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> rle_trip_ok WS HS X flush -> ROOM (fst (deflate_rle_body X flush)) ->
  (snd (deflate_rle_body X flush) = LCont -> RKq Q Z_RLE_HEAD (fst (deflate_rle_body X flush))) ->
  (snd (deflate_rle_body X flush) = LBreak -> RKq Q Z_RLE_TAIL (fst (deflate_rle_body X flush))) ->
  (forall bs, snd (deflate_rle_body X flush) = LRet bs -> RKr Q (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKq Q Z_RLE_HEAD X.
Proof.
  intros Q X C TOK RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (rl_fill_framegG inp WS HS LB X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie]. (* 1.4 model: W5G's SCFGgG keeps g_wrng, g_nraw gone (mmap-port) *) (* D6: W5G's SCFGg has no g_wrap *)
  apply (rle_fillG L WS HS LB flush inp rest0 lo r F fc me CTX HFW Q X C TOK HFL Cain Ctie).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. exact (KR need_more eq_refl).
  - intros X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. exact (KB eq_refl).
  - (* the literal, no scan *)
    intros X1 EF SH.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1. cbn [fst snd] in HOK, CF1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1 & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; unfold MIN_MATCH in *; lia).
    rewrite RS in ES, TI2, FOK.
    rewrite (rl_tally_litG (set_match_length X1 0) ltac:(unfold MIN_MATCH; reflexivity)) in ES, FOK. cbn [fst snd] in FOK.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) (SCFGgG_set_ml inp WS HS LB X1 0 CF1)) as C7.
    destruct (rle_after_tallyG Q (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
    apply (rle_litG L WS HS LB flush inp rest0 lo r F fc me CTX Q (set_match_length X1 0) TI2 ltac:(cbn [ds_lookahead set_match_length]; lia)
             (gg_ws _ _ _ _ _ CF1) (gg_lbs _ _ _ _ _ CF1) A1 A2).
  - (* the scan *)
    intros X1 EF H3 H0.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1. cbn [fst snd] in HOK, CF1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1 & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_rl_scan X1) CF1) as C2.
    apply (rle_scanG L WS HS LB flush inp rest0 lo r F fc me CTX Q X1 TI1 (gg_ws _ _ _ _ _ CF1) (gg_lbs _ _ _ _ _ CF1) ltac:(unfold MIN_MATCH in *; lia) H0
             ltac:(specialize (SSB H3 H0); lia)).
    + intros SHORT.
      rewrite (rl_tally_litG (rl_scan X1) SHORT) in RM, KC, KR, FOK. cbn [fst snd] in FOK.
      pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) C2) as C7.
      destruct (rle_after_tallyG Q (rl_scan X1) (tlit1 (rl_scan X1)) C7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rle_litG L WS HS LB flush inp rest0 lo r F fc me CTX Q (rl_scan X1) TI2 ltac:(rewrite rl_scan_laG; lia)
               (gg_ws _ _ _ _ _ C2) (gg_lbs _ _ _ _ _ C2) A1 A2).
    + intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rl_scan_laG, rl_scan_ssG in MLB.
      assert (CT : SCFGgG inp WS HS LB (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGgG_SF _ _ _ _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK.
      destruct (rle_after_tallyG Q (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (rle_matchG L WS HS LB flush inp rest0 lo r F fc me CTX Q (rl_scan X1) TI2 ltac:(pose proof (ti_ml _ TI2); unfold MIN_MATCH in *; lia)
               ltac:(rewrite rl_scan_laG; lia) ltac:(rewrite rl_scan_ssG; lia) (gg_ws _ _ _ _ _ C2) (gg_lbs _ _ _ _ _ C2) A1 A2).
Qed.

Lemma rle_tailallgG : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgG inp WS HS LB X1 -> hr_tail_ok WS X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  RKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  RKq Q Z_RLE_TAIL X1.
Proof.
  intros Q X1 C (RSS & RSN & FOK & FOKD) RM KR.
  pose proof (SCFGgG_set_insert inp WS HS LB X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = LB /\ ds_w_size (set_insert X1 0) = WS /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (gg_lbs _ _ _ _ _ CT)| split; [exact (gg_ws _ _ _ _ _ CT)| exact (gg_aout _ _ _ _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (rle_tailG L WS HS LB flush inp rest0 lo r F fc me CTX Q X1 HFL).
  -
    intros HF. specialize (FOK HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite hf_tail_finish_eqG in RM, KR. rewrite hf_fstG in RM, KR. rewrite hf_sndG in KR.
    apply (rle_fbBG L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOK| exact CT3| exact (room_OUTrG _ RM)|].
    pose proof (SCFGgG_fbo _ _ _ _ _ _ CT FOK) as CF.
    apply rle_finB14G; [| exact (fbo_pending14G (set_insert X1 0) 1 FOK CT3)| pose proof (g_wrng _ _ _ _ _ CF); lia|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0),
          (negb (ds_pending (flush_block_only (set_insert X1 0) 1) =? 0) || negb (ds_wrap (flush_block_only (set_insert X1 0) 1) =? 0)); exact KR. }
    pose proof (fbo_avail_outG (set_insert X1 0) 1 FOK CT3). lia.
  -
    intros NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply rle_symCG; [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite hf_fstG, hf_sndG in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite hf_fstG in RM, KR. rewrite hf_sndG in KR.
      apply (rle_fbCG L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact FOKD| exact CT3| exact (room_OUTrG _ RM)|].
      apply rle_finCG; [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_outG (set_insert X1 0) 0 FOKD CT3). lia.
Qed.

Lemma rle_loopgG : forall (f : nat) (X : deflate_state),
  SCFGgG inp WS HS LB X -> rle_loop_ok WS HS f X flush -> rtail_safeG WS flush f X -> ROOM (fst (rle_res flush f X)) ->
  RKq (slow_post_genG r F fc L WS HS LB (fst (rle_res flush f X)) (bs_code (snd (rle_res flush f X))) inp rest0 lo me) Z_RLE_HEAD X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HFW HTFBLK HTFB HFL.
  induction f as [|f IH]; intros X C LOK TS RM; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_SG in TS.
  destruct (rbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM |- *.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply rle_tripgG; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rresG inp WS HS LB flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply rle_tripgG; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply rle_tailallgG; [exact C'| exact TS| exact RM|]. apply (rle_epiG L WS HS LB inp rest0 lo r F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fstG, hf_sndG. rewrite hf_fstG in RM.
    apply rle_tripgG; [exact C| exact TOK| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (rle_epiG L WS HS LB inp rest0 lo r F fc me CTX).
Qed.
End RLEG.

Theorem deflate_rle_specgG : fill_window_stmtgG -> tr_flush_block_stmtG -> tr_flush_bits_stmtG -> deflate_rle_stmtgG.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_rle_stmtgG.
  intros until m. intros DR SZ DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WRNG AIN RAO ROOM -> ->.
  unfold Z_DEFLATE_RLE.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (stg_lay _ _ _ _ (proj2 DR)) as LAY.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw & Rgh & Rgl).
  rewrite SZw, SZh, SZl in LAY.
  assert (CTX : slow_ctxG L WS HS LB inp rest0 lo r m) by (constructor; assumption).
  destruct (rle_safe_openG WS HS d flush SAFE SZw SZh) as (DW & LOK & TSAFE).
  assert (C : SCFGgG inp WS HS LB d) by (constructor; assumption).
  rewrite deflate_rle_res in ROOM.

  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_RLE_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  (* 1.4: no GOT read in the prologue (the 1.3.1 got_tables_cells fact is gone with the non-G imports) *)
  carve_frame 128%nat STK.
  do 33 zs. name_mem mP. (* 1.4 prologue         ..        : no GOT read, no sp+0 store; auipc s11 *)
  assert (RM0 : Box (OUT (fst (rle_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rresG inp WS HS LB flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : RINVG L WS HS LB rest0 lo r m d mP).
  { split.
    { apply (DREPG_agree m mP L d DR).
      - eapply ag_blocksG_munch; [rewrite SZw, SZh, SZl; exact LAY| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact SZ|]. split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (rle_loopgG L WS HS LB flush inp rest0 lo r F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE RM0). exact SI. }
  intros ms' P. unfold deflate_rle_postG. rewrite deflate_rle_res. exact P.
Qed.
