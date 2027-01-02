(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_slowG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_slow.v md5                                  (base W5R/P/Zg_slow.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(*         geometry unit g-Zg_slowG: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_slow.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* The premises are the FROZEN statements of lower lemmas that other units prove (slow_tlitG, slow_tlitTG, slow_fillgG, slow_availG, slow_ltailG, slow_aexitG, slow_finG, slow_decideG, slow_fbAG, slow_fbBG, slow_fbCG, slow_fbDG, slow_hashG, slow_lmG, slow_distG, slow_tail1G): where the
   old script calls <dep>, introduce the premise (e.g. intros H_<dep>) and call it as the template
   says a consumer calls <dep>G. Do not prove the premises here. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_slow.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_slow.v md5                                  (base W5R/P/Zg_slow.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                 md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_slow.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 2f70aa482bb85c91d806ae8da556d969 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fb14G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.ZGS_slowW.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Section SLOWG.
Variables (WS HS LB : Z) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HWle : 512 <= WS <= 32768.
Hypothesis HHle : 256 <= HS <= 65536.
Hypothesis HLle : 128 <= LB <= 32768.
Hypothesis HFW : fill_window_stmtgG.
Hypothesis HTFBLK : tr_flush_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis H_tlit : slow_tlit_stmtG.
Hypothesis H_tlitT : slow_tlitT_stmtG.
Hypothesis H_fillg : slow_fillg_stmtG.
Hypothesis H_avail : slow_avail_stmtG.
Hypothesis H_ltail : slow_ltail_stmtG.
Hypothesis H_aexit : slow_aexit_stmtG.
Hypothesis H_fin : slow_fin14_stmtG.  (* mmap-port fb14: the 1.4-model arm *)
Hypothesis H_decide : slow_decide_stmtG.
Hypothesis H_fbA : slow_fbA_stmtG.
Hypothesis H_fbB : slow_fbB_stmtG.
Hypothesis H_fbC : slow_fbC_stmtG.
Hypothesis H_fbD : slow_fbD_stmtG.
Hypothesis H_hash : slow_hash_stmtG.
Hypothesis H_lm : slow_lm_stmtG.
Hypothesis H_dist : slow_dist_stmtG.
Hypothesis H_tail1 : slow_tail1_stmtG.

Ltac tr_groupsH MUf WMf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsB ma ?L ?s |- _ => apply (dsB_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dsBi ma ?L ?s |- _ => apply (dsBi_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dsC ma ?L ?s |- _ => apply (dsC_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dsD ma ?L ?s |- _ => apply (dsD_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dlt ma ?L ?s |- _ => apply (dlt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : ddt ma ?L ?s |- _ => apply (ddt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dbt ma ?L ?s |- _ => apply (dbt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dblc ma ?L ?s |- _ => apply (dblc_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : dheap ma ?L ?s |- _ => apply (dheap_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      | H : ddep ma ?L ?s |- _ => apply (ddep_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; split; [lia | exact I] ]
      end
  end.

Ltac dis_apartS AP := cbn [disjoint_from]; split; [destruct AP as [X|X]; [left; lia | right; lia] | exact I].

Ltac dis_apart AP := cbn [disjoint_from]; split; [destruct AP as [X|X]; [right; lia | left; lia] | exact I].

Local Notation SKq := (SKG L WS HS LB flush rest0 lo r F fc me).
Local Notation SKr := (SKretG L WS HS LB flush rest0 lo r F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTg : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma slow_decg : forall (Q : machine_state -> Prop) (X4 : deflate_state),
  SCFGgG inp WS HS LB X4 -> sdec_ok WS X4 -> ROOM (fst (st_decide X4)) ->
  (snd (st_decide X4) = LCont -> SKq Q Z_SLOW_HEAD (fst (st_decide X4))) ->
  (forall bs, snd (st_decide X4) = LRet bs -> SKr Q (bs_code bs) (fst (st_decide X4))) ->
  KDG L WS HS LB flush rest0 lo r F fc me Q X4.
Proof.
  intros Q X4 C (SV & RLA & D) RM KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie].
  apply (H_decide L WS HS LB flush inp rest0 lo r F fc me CTX Q X4); [exact Rpl| exact Rml| exact Rma| | |].
  -
    intros DC. rewrite DC in D. pose proof D as (PLLA & SL3 & DD & RLA' & FOK).
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_st_sdist' X4) C) as C'.
    assert (ED : st_decide X4 = st_bflush (fst (st_sdist X4)) (snd (st_sdist X4))) by (unfold st_decide; rewrite DC; reflexivity).
    rewrite ED in RM, KC, KR. clear ED.
    intros until m'. intros SI.
    eapply (H_dist L WS HS LB flush inp rest0 lo r F fc me CTX Q X4); [exact SI| exact SV| exact DC| exact D| lia| |].
    + intros B. rewrite B in KC. rewrite st_bflush_false in KC. rewrite fst_pr, snd_pr in KC. exact (KC eq_refl).
    + intros B. specialize (FOK B). rewrite B in RM, KC, KR. rewrite st_bflush_true in RM, KC, KR. rewrite ?fst_pr, ?snd_pr in RM, KC, KR.
      pose proof (SCFGgG_fbo _ _ _ _ _ _ C' FOK) as CF.
      unfold KAG. intros until m'0. intros SI'.
      eapply (H_fbA L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI'| exact FOK| exact (gg_aout _ _ _ _ _ C')| exact (room_OUTg _ RM)|].
      apply (H_aexit L WS HS LB flush inp rest0 lo r F fc me CTX Q _); [exact (gg_aout _ _ _ _ _ CF)| |].
      * intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      * intros A0. replace (cs_avail_out (ds_strm (flush_block_only (fst (st_sdist X4)) 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl).
  -
    intros DC MA. rewrite DC in D. replace (negb (ds_match_available X4 =? 0)) with true in D by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).
    unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
    replace (negb (ds_match_available X4 =? 0)) with true in RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    rewrite st_slit_eq in RM, KC, KR. cbv zeta in RM, KC, KR, S2. cbn [fst snd] in RM, KC, KR.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_slit1 X4) C) as C1.
    assert (LT : forall Y, SCFGgG inp WS HS LB Y -> 0 <= ds_strstart Y -> 1 <= ds_lookahead Y -> ds_strstart Y + ds_lookahead Y <= 2 * WS ->
              ROOM (ltail_st Y) ->
              ((if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LCont -> SKq Q Z_SLOW_HEAD (ltail_st Y)) ->
              (forall bs, (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LRet bs -> SKr Q (bs_code bs) (ltail_st Y)) ->
              SKq Q Z_SLOW_LTAIL Y).
    { intros Y CY Y1 Y2 Y3 RY KCY KRY. apply (H_ltail L WS HS LB flush inp rest0 lo r F fc me CTX Q Y); [lia| lia| exact (gg_aout _ _ _ _ _ CY)| |].
      - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KRY by reflexivity.
        rewrite A0 in KRY. exact (KRY need_more eq_refl).
      - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KCY by reflexivity.
        replace (cs_avail_out (ds_strm Y) =? 0) with false in KCY by (symmetry; apply Z.eqb_neq; exact A0). exact (KCY eq_refl). }
    intros until m'. intros SI.
    eapply (H_tlit L WS HS LB flush inp rest0 lo r F fc me CTX Q X4); [exact SI| exact SV| exact SS1| lia| | ].
    + intros B. apply Z.eqb_neq in B. rewrite B in RM, KC, KR, S2. destruct S2 as (Y1 & Y2 & Y3).
      apply LT; [exact C1| exact Y1| exact Y2| exact Y3| exact RM| exact KC| exact KR].
    + intros B. apply Z.eqb_eq in B. rewrite B in RM, KC, KR, S2. destruct S2 as (Y1 & Y2 & Y3). specialize (FOK B).
      pose proof (SCFGgG_fbo _ _ _ _ _ _ C1 FOK) as CF.
      intros until m'0. intros SI'.
      eapply (H_fbB L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI'| exact FOK| exact (gg_aout _ _ _ _ _ C1)| |].
      * apply room_OUTg. destruct RM as [RM]. constructor. rewrite (OUT_SF _ _ (SF_ltail_st _)) in RM. exact RM.
      * apply LT; [exact CF| exact Y1| exact Y2| exact Y3| exact RM| exact KC| exact KR].
  -
    intros DC MA. unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
    replace (negb (ds_match_available X4 =? 0)) with false in RM, KC, KR by (symmetry; apply negb_false_iff; apply Z.eqb_eq; exact MA).
    rewrite st_avail_eq in RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    apply (H_avail L WS HS LB flush inp rest0 lo r F fc me CTX Q X4); [lia| lia| exact (KC eq_refl)].
Qed.

Lemma slow_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> strip_ok WS HS X flush -> ROOM (fst (st_sbody X flush)) ->
  (snd (st_sbody X flush) = LCont -> SKq Q Z_SLOW_HEAD (fst (st_sbody X flush))) ->
  (snd (st_sbody X flush) = LBreak -> SKq Q Z_SLOW_TAIL (fst (st_sbody X flush))) ->
  (forall bs, snd (st_sbody X flush) = LRet bs -> SKr Q (bs_code bs) (fst (st_sbody X flush))) ->
  SKq Q Z_SLOW_HEAD X.
Proof.
  intros Q X C TOK RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (fill_framegG inp WS HS LB X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie].
  unfold SKG. intros until m'. intros SI.
  eapply (H_fillg L WS HS LB flush inp rest0 lo r F fc me CTX HFW Q X); [exact SI| exact TOK| exact HFL| exact Cain| exact Ctie| | | |].
  -
    intros X1 EF.
    assert (ES : st_sbody X flush = (X1, LRet need_more)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KR. rewrite fst_pr, snd_pr in KR. exact (KR need_more eq_refl).
  -
    intros X1 EF.
    assert (ES : st_sbody X flush = (X1, LBreak)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KB. rewrite fst_pr, snd_pr in KB. exact (KB eq_refl).
  -
    intros X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. rewrite fst_pr in CF1. rewrite fst_pr, snd_pr in HOK.
    destruct (shash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & DOK).
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_hash_st X1) CF1) as CH.
    assert (E4 : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    apply (H_hash L WS HS LB flush inp rest0 lo r F fc me CTX Q X1 SV1 LA3).
    apply (H_lm L WS HS LB flush inp rest0 lo r F fc me CTX Q (hash_st X1) (hash_hh X1)).
    + exact Rml.
    + exact Rlazy.
    + rewrite (gg_ws _ _ _ _ _ CF1) in Rsl. unfold hash_st, RefDeflSlow2.ins_str. dsred. lia.
    + reflexivity.
    + unfold hash_hh. rewrite (gg_hs _ _ _ _ _ CF1) in Rhb, Rhm.
      pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH.
      pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH. lia.
    + exact Rstrat.
    + exact LMOK.
    + exact (proj1 DOK).
    + apply slow_decg; [exact (SCFGgG_SF _ _ _ _ _ _ E4 CF1)| exact DOK| exact RM| exact KC| exact KR].
  -
    intros X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. rewrite fst_pr in CF1. rewrite fst_pr, snd_pr in HOK.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    apply slow_decg; [exact (SCFGgG_SF _ _ _ _ _ _ (SF_prev_st X1) CF1)| exact DOK| exact RM| exact KC| exact KR].
Qed.

Lemma slow_tail2g : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y <= 2 * WS ->
  (flush = Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r me (tail_st Y) m' ->
     evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x660)%Z)) fc None m' (seg_rom psegs))) ->
  (flush <> Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r me (tail_st Y) m' ->
     evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x67c)%Z)) fc None m' (seg_rom psegs))) ->
  SKq Q (symaddr (Symbols.Plain.s_deflate_slow + 0x640)%Z) Y.
Proof.
  intros Q Y Rss HK HKD. unfold SKG. intros until m'. intros (DR & DSZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof DSZ as DSZc. unfold dszG in DSZc. destruct DSZc as (SZw0 & SZh0 & SZl0).
  open_A GA. open_D GD.
  pose proof (iog_os _ _ _ _ _ _ _ IO) as OSP.
  lay_openG LAY. pose proof (lgo_Ss _ _ _ _ LAY) as SSP. pose proof (lgo_sw _ _ _ _ LAY) as SWP. pose proof (lgo_sp _ _ _ _ LAY) as SPP. pose proof (lgo_sh _ _ _ _ LAY) as SHP. pose proof (lgo_sb _ _ _ _ LAY) as SBP. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU. unfold Z_FINISH in HK, HKD.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zs. zs. zstep.
  eapply (evt_cut psegs (fun ms' => ms' = MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart Y)) (wz (if ds_strstart Y <? 2 then ds_strstart Y else 2)) (wz 2)
                                                  y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x654)%Z)) fc None mA (seg_rom psegs))).
  { if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    - apply evt_done. unfold slowR. replace (ds_strstart Y <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    - zs. apply evt_done. unfold slowR. replace (ds_strstart Y <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  intros ms' ->. unfold slowR.
  assert (Rins : 0 <= (if ds_strstart Y <? 2 then ds_strstart Y else 2) <= 2) by (destruct (Z.ltb_spec (ds_strstart Y) 2); lia).
  (* 1.4: bne s1 (flush) directly, no ld a1,16(sp) reload *)
  zs. zs. name_mem mB. zstep.
  assert (SI : SINVG L WS HS LB flush rest0 lo r me (tail_st Y) mB).
  { assert (ZS' : dzs mB L (ds_strm Y)) by (eapply dzs_munch; [exact ZS| exact MUf| exact WMf| dis_apartS SSP]).
    assert (Gwin' : dwinG mB L Y) by (eapply dwinG_munch; [exact Gwin| exact MUf| exact WMf| lia| dis_apart SWP]).
    assert (Gprev' : dprevG mB L Y) by (eapply dprevG_munch; [exact Gprev| exact MUf| exact WMf| lia| dis_apart SPP]).
    assert (Ghead' : dheadG mB L Y) by (eapply dheadG_munch; [exact Ghead| exact MUf| exact WMf| (rewrite SZh0; lia)| dis_apart SHP]).
    assert (Gpend' : dpendG mB L Y) by (eapply dpendG_munch; [exact Gpend| exact MUf| exact WMf| (rewrite SZl0; lia)| dis_apart SBP]).
    tr_groupsH MUf WMf.
    split; [split|].
    - exact ZS'.
    - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [unfold dszG, tail_st; cbn [ds_w_size ds_hash_size ds_lit_bufsize]; exact DSZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); dis_apartS OSP|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  replace (wz (ds_strstart Y)) with (wz (ds_strstart (tail_st Y))) by reflexivity.
  if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - eapply (HKD ltac:(lia)). exact SI.
  - eapply (HK ltac:(lia)). exact SI.
Qed.

Lemma slow_symD : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> SKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r me Z1 m' ->
     evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x684)%Z)) fc None m' (seg_rom psegs))) ->
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me Z1 m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x67c)%Z)) fc None m' (seg_rom psegs)).
Proof.
  intros Q Z1 Rsn K0 KD. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO]. open_D GD. unfold slowR.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  -
    zs. unfold SKret, Z_SLOW_EPI in K0. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KD ltac:(lia)). exact SI.
Qed.

Lemma slow_finD : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  SKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  SKxG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate_slow + 0x7fc)%Z) Z0.
Proof.
  intros Q Z0 Rao KR. unfold SKxG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold SKretG, Z_SLOW_EPI in KR.
  zs. zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1)) by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); f_equal; lia).
    eapply KR. exact SI.
  - zs. replace (wz 1) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1)) by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.

Lemma slow_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgG inp WS HS LB X1 -> stail_ok WS X1 flush -> flush <> Z_NO_FLUSH -> ROOM (fst (slow_tailres X1 flush)) ->
  SKr Q (bs_code (snd (slow_tailres X1 flush))) (fst (slow_tailres X1 flush)) ->
  SKq Q Z_SLOW_TAIL X1.
Proof.
  intros Q X1 C (SV & RSS & MA1 & S2) HNF RM KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie].
  assert (ETL : slow_tailres X1 flush = deflate_tail (tail_st (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)) flush) by reflexivity.
  rewrite ETL in RM, KR. clear ETL. cbv zeta in S2.

  assert (T2 : forall s2, s2 = (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) -> SCFGgG inp WS HS LB s2 -> SKq Q (symaddr (Symbols.Plain.s_deflate_slow + 0x640)%Z) s2).
  { intros s2 E2 C2. rewrite <- E2 in RM, KR, S2. clear E2. destruct S2 as (RS2 & RSN & FOK & FOKD).
    assert (CT : ds_lit_bufsize (tail_st s2) = LB /\ ds_w_size (tail_st s2) = WS /\ 0 <= cs_avail_out (ds_strm (tail_st s2)) < 2^31)
      by (split; [exact (gg_lbs _ _ _ _ _ C2)| split; [exact (gg_ws _ _ _ _ _ C2)| exact (gg_aout _ _ _ _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    apply (slow_tail2g Q s2); [lia| |].
    -
      intros HF. specialize (FOK HF). replace (deflate_tail (tail_st s2) flush) with (deflate_tail (tail_st s2) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
      rewrite deflate_tail_finish_eq in RM, KR. rewrite fst_pr in RM, KR. rewrite snd_pr in KR.
      intros until m'. intros SI.
      eapply (H_fbC L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact CT3| exact (room_OUTg _ RM)|].
      assert (CTS : SCFGgG inp WS HS LB (tail_st s2)) by (destruct C2; constructor; assumption).
      pose proof (SCFGgG_fbo _ _ _ _ _ _ CTS FOK) as CF.
      apply (H_fin L WS HS LB flush inp rest0 lo r F fc me CTX Q _); [| exact (fbo_pendingG (tail_st s2) 1 FOK CT3)| pose proof (W5G.P.Zg_slow_frameG.g_wrng _ _ _ _ _ CF); lia|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (tail_st s2) 1)) =? 0), (ds_pending (flush_block_only (tail_st s2) 1) =? 0),
            (ds_wrap (flush_block_only (tail_st s2) 1) =? 0); exact KR. }
      pose proof (fbo_avail_outG (tail_st s2) 1 FOK CT3). lia.
    -
      intros NF. specialize (FOKD NF). rewrite (deflate_tail_nf_eq (tail_st s2) flush NF) in RM, KR.
      apply slow_symD; [cbn [ds_sym_next tail_st set_insert]; clear - RSN; lia| |].
      + intros S0. replace (ds_sym_next (tail_st s2) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
        rewrite fst_pr, snd_pr in KR. exact KR.
      + intros S1. specialize (FOKD S1). replace (ds_sym_next (tail_st s2) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
        rewrite fst_pr in RM, KR. rewrite snd_pr in KR.
        intros until m'. intros SI.
        eapply (H_fbD L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact CT3| exact (room_OUTg _ RM)|].
        apply slow_finD; [|].
        2:{ destruct (cs_avail_out (ds_strm (flush_block_only (tail_st s2) 0)) =? 0); exact KR. }
        pose proof (fbo_avail_outG (tail_st s2) 0 FOKD CT3). lia. }
  apply (H_tail1 L WS HS LB flush inp rest0 lo r F fc me CTX Q X1); [exact Rma| |].
  - intros M0. apply T2; [|exact C]. replace (ds_match_available X1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact M0). reflexivity.
  - intros M1. specialize (MA1 M1). rewrite Cws in Rsl.
    intros until m'. intros SI.
    eapply (H_tlitT L WS HS LB flush inp rest0 lo r F fc me CTX Q X1); [exact SI| exact SV| exact MA1| lia| ].
    apply T2; [|exact (SCFGgG_SF _ _ _ _ _ _ (SF_break1_st X1) C)].
    replace (ds_match_available X1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact M1). reflexivity.
Qed.

Lemma slow_loopg : forall (f : nat) (X : deflate_state),
  SCFGgG inp WS HS LB X -> sloop_ok WS HS f X flush -> tail_safeG WS flush f X -> ROOM (fst (slow_res flush f X)) ->
  SKq (slow_post_genG r F fc L WS HS LB (fst (slow_res flush f X)) (bs_code (snd (slow_res flush f X))) inp rest0 lo me) Z_SLOW_HEAD X.
Proof using WS HS LB L flush inp rest0 lo r F fc me CTX HWle HHle HLle HFW HTFBLK HTFB HFL H_tlit H_tlitT H_fillg H_avail H_ltail H_aexit H_fin H_decide H_fbA H_fbB H_fbC H_fbD H_hash H_lm H_dist H_tail1.
  induction f as [|f IH]; intros X C LOK TS RM; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite tail_safe_SG in TS.
  destruct (sbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  rewrite slow_res_S in RM |- *.
  remember (snd (st_sbody X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply slow_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_resgG inp WS HS LB flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    pose proof (sbody_break_flush X flush ES) as HNF.
    apply slow_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_tailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply slow_tailallg; [exact C'| exact TS| exact HNF| exact RM|]. apply (slow_epiG L WS HS LB flush inp rest0 lo r F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_pr, snd_pr. rewrite fst_pr in RM.
    apply slow_tripg; [exact C| exact TOK| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (slow_epiG L WS HS LB flush inp rest0 lo r F fc me CTX).
Qed.
End SLOWG.

Lemma deflate_slow_specgG_of : slow_tlit_stmtG -> slow_tlitT_stmtG -> slow_fillg_stmtG -> slow_avail_stmtG -> slow_ltail_stmtG -> slow_aexit_stmtG -> slow_fin14_stmtG -> slow_decide_stmtG -> slow_fbA_stmtG -> slow_fbB_stmtG -> slow_fbC_stmtG -> slow_fbD_stmtG -> slow_hash_stmtG -> slow_lm_stmtG -> slow_dist_stmtG -> slow_tail1_stmtG -> deflate_slow_specG_stmt.
Proof.
  intros H_tlit H_tlitT H_fillg H_avail H_ltail H_aexit H_fin H_decide H_fbA H_fbB H_fbC H_fbD H_hash H_lm H_dist H_tail1.
  unfold deflate_slow_specG_stmt. intros HFW HTFBLK HTFB.
  unfold deflate_slow_stmtgG.
  intros until m. intros DR DSZ DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WRNG AIN AOUT ROOM -> ->.
  unfold Z_DEFLATE_SLOW.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof DSZ as (SZw & SZh & SZl).
  pose proof (proj2 DR) as ST1. destruct ST1 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GEO1].
  pose proof (geoG_ranges _ GEO1) as (RgW & RgH & RgL).
  assert (HWle' : 512 <= WS <= 32768) by lia. assert (HHle' : 256 <= HS <= 65536) by lia. assert (HLle' : 128 <= LB <= 32768) by lia.
  pose proof (proj2 DR) as ST0. destruct ST0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY GEO0].
  rewrite SZw, SZh, SZl in LAY.
  assert (CTX : slow_ctxG L WS HS LB inp rest0 lo r m) by (constructor; [exact LO| exact SP16| exact LAY| exact BEL| exact IO| exact RELRO| exact DIN]).
  destruct SAFE as (DW & LOK & TSAFE).
  rewrite SZw, SZh in LOK.
  try rewrite SZw in TSAFE.
  assert (C : SCFGgG inp WS HS LB d) by (constructor; assumption).
  rewrite deflate_slow_res in ROOM.
  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_SLOW_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  carve_frame 128%nat STK.
  do 33 zs. name_mem mP.
  assert (RM0 : Box (OUT (fst (slow_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_resgG inp WS HS LB flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : SINVG L WS HS LB flush rest0 lo r m d mP).
  { split.
    { apply (DREPG_agree m mP L d DR).
      - eapply ag_blocksG_munch; [rewrite SZw, SZh, SZl; exact LAY| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact DSZ|].
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (slow_loopg WS HS LB L flush inp rest0 lo r F fc m CTX HWle' HHle' HLle' HFW HTFBLK HTFB HFL H_tlit H_tlitT H_fillg H_avail H_ltail H_aexit H_fin H_decide H_fbA H_fbB H_fbC H_fbD H_hash H_lm H_dist H_tail1 (lz_fuel d) d C LOK TSAFE RM0). exact SI. }
  intros ms' P. unfold deflate_slow_postG. rewrite deflate_slow_res. exact P.
Qed.
