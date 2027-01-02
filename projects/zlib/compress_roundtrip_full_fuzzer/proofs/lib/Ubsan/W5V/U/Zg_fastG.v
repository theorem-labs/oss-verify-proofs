(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fastG — U G copy of                 at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* gp-strip (                  ): live W5V/U/Zg_fast.v md5                                 , record proofs -> DEV STUB (record-base) *)
(*                   (u5/gfix28): the r16 copy md5          at 1.4: the tail's finish lemma in the general 1.4 form (no
   wrap <> 0; ASan       Zg_fastG's), fbo_pendingGU (a copy of       Zg_fb14G.fbo_pendingG), the finish arm through
         's fast_finB14G with SCFGgG's new gg_wrng, and the top's new `- 2 <= ds_wrap d <= 2` premise (WRNG). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_fast_fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_hashG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_distG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_fbAG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_fbBG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_fbCG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_tailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma st_bflush_true'G : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_bflush_true' |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_bflush_true';
  eassumption | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_bflush_true'; eauto]. Qed. (*
  G: ident *)

(*                    zlib 1.4's FLUSH_BLOCK(s, 1) with no room answers finish_started only if output is pending or a
   wrapper follows. At G the top covers raw deflate (wrap 0), so this is the general form (ASan W5G/P Zg_fastG's), with
   no `ds_wrap <> 0` premise (the 1.4 base's deflate_tail_finish_eq' takes one). *)
Lemma deflate_tail_finish_eq'G : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1,
    if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0
    then (if negb (ds_pending (flush_block_only t 1) =? 0) || negb (ds_wrap (flush_block_only t 1) =? 0)
          then finish_started else finish_done)
    else finish_done).
Proof.
  intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta.
  destruct (_ =? 0); [destruct (_ || _)|]; reflexivity.
Qed.

(*                    the pending count the 1.4 finish arm reads, from flush_ok at every geometry (a copy of ASan's
   W5G/P/Zg_fb14G.fbo_pendingG, mmap-port fb14). *)
Lemma fbo_pendingGU : forall X last, flush_ok X last -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  0 <= ds_pending (flush_block_only X last) < 2^64.
Proof.
  intros X last F RA. destruct (flush_ok_fboG X last (ds_lit_bufsize X) F eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RP & _).
  destruct (tfb_keep X last) as (_ & _ & _ & EAO). pose proof (fbo3_strm X last) as ES.
  rewrite fbo_eq.
  assert (EL : fp_len (fbo3 X last) = if cs_avail_out (ds_strm X) <? ds_pending (fbo3 X last) then cs_avail_out (ds_strm X) else ds_pending (fbo3 X last)).
  { unfold fp_len. rewrite ES, EAO, wrap32_id by lia. reflexivity. }
  destruct (fp_len (fbo3 X last) =? 0) eqn:E0; [lia|].
  unfold fp_tail. cbv zeta.
  destruct (_ - _ =? 0); dsred; rewrite ?EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending (fbo3 X last))); lia.
Qed.

Lemma st_tally_hiG : forall s, 3 <= ds_match_length s -> st_tally s = st_dist s.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_hi |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_hi;
  eassumption | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_hi; eauto]. Qed. (*
  G: ident *)

Lemma st_tally_loG : forall s, ds_match_length s < 3 -> st_tally s = st_lit s.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_lo |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_lo;
  eassumption | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.st_tally_lo; eauto]. Qed. (*
  G: ident *)

Section FASTG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation FKq := (FKG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation FKr := (FKretG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTfG : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.room_OUTf |
  intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.room_OUTf;
  eassumption | intros; eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_fast.room_OUTf; eauto]. Qed. (*
  G: ident *)

Lemma fast_siteAG : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgG inp WS HS LB X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> FKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> FKq Q Z_FAST_HEAD (flush_block_only X7 0)) ->
  FKAG L WS HS LB flush rest0 lo r fj F fc me Q X7.
Proof using All.
  intros Q X7 SC FO FE RM HA HB. unfold FKAG. intros y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' INV.
  eapply fast_fbAG; try eassumption.
  - destruct SC as [_ _ _ _ _ _ A _]. exact A.
  - exact (room_OUTfG _ RM).
  - pose proof (SCFGgG_fbo _ _ _ _ _ _ SC FO) as SC'.
    eapply fast_aexitG; try eassumption.
    + destruct SC' as [_ _ _ _ _ _ A _]. exact A.
Qed.

Lemma fast_tallygG : forall (Q : machine_state -> Prop) (s3 : deflate_state),
  SCFGgG inp WS HS LB s3 -> tally_ok WS s3 -> ftally_fe s3 -> ROOM (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3)))) ->
  (snd (st_bflush (fst (st_tally s3)) (snd (st_tally s3))) = LCont -> FKq Q Z_FAST_HEAD (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3))))) ->
  (forall bs, snd (st_bflush (fst (st_tally s3)) (snd (st_tally s3))) = LRet bs -> FKr Q (bs_code bs) (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3))))) ->
  (3 <= ds_match_length s3 -> FKDG L WS HS LB flush rest0 lo r fj F fc me Q s3) /\ (ds_match_length s3 < 3 -> FKq Q Z_FAST_LIT s3).
Proof using All.
  intros Q s3 C (SV & RLA & DOK & RLA7 & FOK) FE RM KC KR.
  unfold ftally_fe in FE.
  pose proof C as [Cws Chs Clbs Cwrap Cwrng Cain Caout Ctie].
  assert (BF : forall X7, fst (st_tally s3) = X7 -> SCFGgG inp WS HS LB X7 ->
    (snd (st_tally s3) = false -> FKq Q Z_FAST_HEAD X7) /\ (snd (st_tally s3) = true -> FKAG L WS HS LB flush rest0 lo r fj F fc me Q X7)).
  { intros X7 E7 C7. rewrite E7 in RM, KC, KR, FOK, FE. split.
    - intros B. rewrite B, st_bflush_false, fst_prf, snd_prf in KC. exact (KC eq_refl).
    - intros B. specialize (FOK B). specialize (FE B). rewrite B, st_bflush_true'G in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
      apply fast_siteAG; [exact C7| exact FOK| exact FE| exact RM| |].
      + intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl). }
  split.
  -
    intros ML3. rewrite (st_tally_hiG s3 ML3) in BF.
    destruct (BF (fst (st_dist s3)) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_st_dist s3) C)) as [B0 B1].
    apply (fast_distG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q s3 SV ML3 (DOK ltac:(unfold MIN_MATCH; lia)) RLA B0 B1).
  -
    intros ML2. rewrite (st_tally_loG s3 ML2), tally_lit_eq in BF.
    destruct (BF (tlit1 s3) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 s3) C)) as [B0 B1]. rewrite snd_prf in B0, B1.
    unfold FKG. intros until m'. intros SI.
    eapply (fast_litG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q s3); [exact SI| exact SV| lia| |].
    + intros NE. apply B0. apply Z.eqb_neq. exact NE.
    + intros EQ. apply B1. apply Z.eqb_eq. exact EQ.
Qed.

Lemma fast_tripgG : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> trip_ok WS HS X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> ftrip_fe X flush -> ROOM (fst (st_body X flush)) ->
  (snd (st_body X flush) = LCont -> FKq Q Z_FAST_HEAD (fst (st_body X flush))) ->
  (snd (st_body X flush) = LBreak -> FKq Q Z_FAST_TAIL (fst (st_body X flush))) ->
  (forall bs, snd (st_body X flush) = LRet bs -> FKr Q (bs_code bs) (fst (st_body X flush))) ->
  FKq Q Z_FAST_HEAD X.
Proof using All.
  intros Q X C TOK BSB TFE RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (fill_framegG inp WS HS LB X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrap Cwrng Cain Caout Ctie].
  eapply (fast_fillG L WS HS LB flush inp rest0 lo r fj F fc me CTX HFW Q X TOK HFL Cwrap Cain Ctie BSB).
  -
    intros X1 EF.
    assert (ES : st_body X flush = (X1, LRet need_more)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KR. rewrite fst_prf, snd_prf in KR. exact (KR need_more eq_refl).
  -
    intros X1 EF.
    assert (ES : st_body X flush = (X1, LBreak)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KB. rewrite fst_prf, snd_prf in KB. exact (KB eq_refl).
  -
    intros X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK.
    unfold ftrip_fe in TFE. rewrite EF in TFE. rewrite snd_prf, fst_prf in TFE. specialize (TFE eq_refl).
    rewrite (st_hash_hi X1 LA3) in TFE. cbn [fst snd] in TFE.
    destruct (hash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & TOK7).
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_ins_str X1 (ds_strstart X1)) CF1) as C2.
    apply (fast_hashG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X1 SV1 LA3).
    +
      intros LMF. rewrite (st_match_false _ _ LMF) in RM, KC, KR, TOK7, TFE.
      destruct (fast_tallygG Q _ C2 TOK7 TFE RM KC KR) as [KD KL].
      apply (fast_mtestG L WS HS LB flush inp rest0 lo r fj F fc me CTX); [| exact KD| exact KL].
      destruct TOK7 as (SV2 & _). exact (ti_ml _ SV2).
    +
      intros LMT. rewrite (st_match_true _ _ LMT) in RM, KC, KR, TOK7, TFE.
      assert (C3 : SCFGgG inp WS HS LB (set_match_length (fst (longest_match (ins_str X1 (ds_strstart X1)) (hash_hh X1))) (snd (longest_match (ins_str X1 (ds_strstart X1)) (hash_hh X1))))).
      { destruct (longest_match_ms (ins_str X1 (ds_strstart X1)) (hash_hh X1)) as (ms & E). rewrite E. refine (SCFGgG_SF _ _ _ _ _ _ _ C2). reflexivity. }
      destruct (fast_tallygG Q _ C3 TOK7 TFE RM KC KR) as [KD KL].
      apply (fast_lmG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q _ _ (LMOK LMT)).
      * intros ML3. apply KD. exact ML3.
      * intros ML2. apply KL. exact ML2.
  -
    intros X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_lo X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK.
    unfold ftrip_fe in TFE. rewrite EF in TFE. rewrite snd_prf, fst_prf in TFE. specialize (TFE eq_refl).
    rewrite (st_hash_lo X1 LA3) in TFE. cbn [fst snd] in TFE. rewrite st_match_nil in TFE.
    destruct (hash_ok_lo _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & TOK7).
    destruct (fast_tallygG Q _ CF1 TOK7 TFE RM KC KR) as [KD KL].
    apply (fast_mtestG L WS HS LB flush inp rest0 lo r fj F fc me CTX); [exact (ti_ml _ SV1)| exact KD| exact KL].
Qed.

Lemma fast_tailallgG : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgG inp WS HS LB X1 -> tail_ok WS X1 flush -> ftail_fe1 X1 flush -> ROOM (fst (fast_tailres X1 flush)) ->
  FKr Q (bs_code (snd (fast_tailres X1 flush))) (fst (fast_tailres X1 flush)) ->
  FKq Q Z_FAST_TAIL X1.
Proof using All.
  intros Q X1 C (RSS & RSN & FOK & FOKD) (TF1 & TF2) RM KR.
  pose proof (SCFGgG_tail_st _ _ _ _ _ C) as CT.
  assert (CT3 : 0 <= cs_avail_out (ds_strm (tail_st X1)) < 2^31)
    by (destruct CT as [_ _ _ _ _ _ A _]; exact A).
  unfold fast_tailres in RM, KR.
  apply (fast_tail1G L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X1); [lia| exact HFL| |].
  -
    intros HF. specialize (FOK HF). specialize (TF1 HF).
    replace (deflate_tail (tail_st X1) flush) with (deflate_tail (tail_st X1) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eq'G in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    intros until m'. intros SI.
    eapply (fast_fbBG L WS HS LB flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact TF1| exact CT3| exact (room_OUTfG _ RM)|].
    (*                    the 1.4-model arm fast_finB14G (no wrap <> 0), as ASan W5G/P Zg_fastG l.235-238 *)
    pose proof (SCFGgG_fbo _ _ _ _ _ _ CT FOK) as CF.
    apply (fast_finB14G L WS HS LB flush inp rest0 lo r fj F fc me CTX Q (flush_block_only (tail_st X1) 1));
      [destruct CF as [_ _ _ _ _ _ A _]; exact A| exact (fbo_pendingGU (tail_st X1) 1 FOK CT3)| pose proof (gg_wrng _ _ _ _ _ CF); lia|
       destruct (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 1)) =? 0), (ds_pending (flush_block_only (tail_st X1) 1) =? 0),
         (ds_wrap (flush_block_only (tail_st X1) 1) =? 0); exact KR].
  -
    intros NF. rewrite (deflate_tail_nf_eq (tail_st X1) flush NF) in RM, KR.
    apply (fast_symCG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q _); [cbn [ds_sym_next tail_st set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (tail_st X1) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite fst_prf, snd_prf in KR. exact KR.
    + intros S1. specialize (FOKD NF S1). specialize (TF2 NF). replace (ds_sym_next (tail_st X1) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
      assert (S1' : ds_sym_next X1 <> 0) by (cbn [ds_sym_next tail_st set_insert] in S1; exact S1).
      specialize (TF2 S1').
      intros until m'. intros SI.
      eapply (fast_fbCG L WS HS LB flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact TF2| exact CT3| exact (room_OUTfG _ RM)|].
      apply (fast_finCG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q (flush_block_only (tail_st X1) 0));
        [destruct (SCFGgG_fbo _ _ _ _ _ _ CT FOKD) as [_ _ _ _ _ _ A _]; exact A| destruct (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 0)) =? 0); exact KR].
Qed.

Lemma fast_loopgG : forall (f : nat) (X : deflate_state),
  SCFGgG inp WS HS LB X -> loop_ok WS HS f X flush -> ftail_safeG WS flush f X -> fbs_ok f X flush -> floop_fe f X flush -> ftail_fe flush f X ->
  ROOM (fst (fast_res flush f X)) ->
  FKq (slow_post_genG r F fc L WS HS LB (fst (fast_res flush f X)) (bs_code (snd (fast_res flush f X))) inp rest0 lo me) Z_FAST_HEAD X.
Proof using All.
  induction f as [|f IH]; intros X C LOK TS FBS FE TFE RM; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite ftail_safe_SG in TS.
  rewrite fbs_ok_S in FBS. destruct FBS as [BSB FBS]. rewrite floop_fe_S in FE. destruct FE as [TFE1 FE].
  rewrite ftail_fe_S in TFE.
  destruct (fbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  rewrite fast_res_S in RM |- *.
  destruct (snd (st_body X flush)) as [| |bs] eqn:ES.
  -
    apply fast_tripgG; [exact C| exact TOK| exact BSB| exact TFE1| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_fresG inp WS HS LB flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply fast_tripgG; [exact C| exact TOK| exact BSB| exact TFE1| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_ftailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply fast_tailallgG; [exact C'| exact TS| exact TFE| exact RM|]. apply (fast_epiG L WS HS LB flush inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf. rewrite fst_prf in RM.
    apply fast_tripgG; [exact C| exact TOK| exact BSB| exact TFE1| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (fast_epiG L WS HS LB flush inp rest0 lo r fj F fc me CTX).
Qed.
End FASTG.

Theorem deflate_fast_specgG : fill_window_stmtgG -> tr_flush_block_stmtEG -> tr_flush_bits_stmtG -> deflate_fast_stmtgG.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_fast_stmtgG.
  intros L WS HS LB d flush inp rest0 lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  intros DR SZ DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WRNG WRP AIN AOUT ROOM FBS FFE E0 E1.
  subst a0 a1.
  unfold Z_DEFLATE_FAST.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (proj2 DR) as ST. destruct ST as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY0 _].
  pose proof LAY0 as LAY.
  destruct SZ as (SZw & SZh & SZl). rewrite SZw, SZh, SZl in LAY.
  assert (CTX : slow_ctxG L WS HS LB inp rest0 lo r m).
  { constructor; [unfold Z_FAST_STACK in LO; unfold Z_SLOW_STACK; unfold r; cbn [r_sp]; lia| exact SP16| exact LAY| exact BEL| exact IO| exact RELRO| exact DIN]. }
  destruct (fast_safe_openG WS HS d flush SAFE SZw SZh) as (DW & LOK & TSAFE).
  assert (C : SCFGgG inp WS HS LB d) by (constructor; assumption).
  assert (DWc := DW). destruct DWc as [_ _ _ _ WLB WSZ HSZ _]. rewrite SZw in WSZ. rewrite SZh in HSZ.
  rewrite deflate_fast_res in ROOM.
  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_FAST_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl RtImageU.rtu_psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl RtImageU.rtu_psegs m) as WMf.
  carve_frame 112%nat STK.
  repeat zs.
  assert (NZ : dl_As L <> 0) by lia.
  assert (EQ : bv_eqb (wz (dl_As L)) (wz 0) = false).
  { destruct (bv_eqb (wz (dl_As L)) (wz 0)) eqn:E; [|reflexivity]. unfold bv_eqb in E. rewrite !unsigned_lit in E by lia. apply Z.eqb_eq in E. lia. }
  rewrite EQ.
  repeat zs.
  pose proof (lgo_s _ _ _ _ LAY) as (_ & AL16 & _).
  assert (A7 : Z.land (dl_As L) 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. lia. }
  rewrite A7, bv_eqb_refl. cbn [negb].
  repeat zs.
  destruct FFE as [FE TFE].
  match type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in * end.
  assert (RM0 : Box (OUT (fst (fast_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_fresG inp WS HS LB flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : FINVG L WS HS LB flush rest0 lo r fj m d m0).
  { split.
    { apply (DREPG_agree m m0 L d DR).
      - eapply ag_blocksG_munch; [exact LAY0| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact (conj SZw (conj SZh SZl))|].
    split; [apply (dout_munch _ m m0 L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  try rewrite (zb_lxor_ones (dl_As L + 212)) by lia.
  try rewrite (zb_lxor_ones (dl_As L + 2504)) by lia.
  try replace (wz (-1)) with (wz 18446744073709551615) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (fast_loopgG L WS HS LB flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE FBS FE TFE RM0) as K.
  unfold FKG in K.
  eapply evt_mono.
  { refine (K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 SI). }
  intros ms' P. unfold deflate_fast_postG. rewrite deflate_fast_res. exact P.
Qed.
