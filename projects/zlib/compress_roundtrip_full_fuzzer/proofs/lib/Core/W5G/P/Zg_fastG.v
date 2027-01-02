(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_fastG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_fast.v md5                                  (base W5R/P/Zg_fast.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(*         geometry unit g-Zg_fastG: prove each frozen W5R/P/ZGS_fast.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_fast.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* The premises are the FROZEN statements of lower lemmas that other units prove (fast_fbAG, fast_fbBG, fast_fbCG, fast_fillG, fast_hashG, fast_mtestG, fast_lmG, fast_litG, fast_aexitG, fast_tail1G, fast_symCG, fast_finBG, fast_finCG, fast_distG): where the
   old script calls <dep>, introduce the premise (e.g. intros H_<dep>) and call it as the template
   says a consumer calls <dep>G. Do not prove the premises here. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_fast.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_fast.v md5                                  (base W5R/P/Zg_fast.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                 md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 5430c3553c65b43b7e4052572136c63e *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fb14G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.ZGS_fastW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)

(* accessors of the SCFGgG record, by destructuring (the record's projections are not used directly) *)
Lemma gws : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> ds_w_size X = WS.
Proof. intros inp WS HS LB X [A _ _ _ _ _ _]. exact A. Qed.
Lemma ghs : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> ds_hash_size X = HS.
Proof. intros inp WS HS LB X [_ A _ _ _ _ _]. exact A. Qed.
Lemma glbs : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> ds_lit_bufsize X = LB.
Proof. intros inp WS HS LB X [_ _ A _ _ _ _]. exact A. Qed.
Lemma gai : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> cs_avail_in (ds_strm X) < 2^31.
Proof. intros inp WS HS LB X [_ _ _ _ A _ _]. exact A. Qed.
Lemma gaout : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> 0 <= cs_avail_out (ds_strm X) < 2^31.
Proof. intros inp WS HS LB X [_ _ _ _ _ A _]. exact A. Qed.
Lemma gtie : forall inp WS HS LB X, SCFGgG inp WS HS LB X -> din_tieP inp X.
Proof. intros inp WS HS LB X [_ _ _ _ _ _ A]. exact A. Qed.

Lemma st_bflush_true' : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

(* zlib 1.4 FLUSH_BLOCK(s, 1): with no room, finish_started only if output is pending or a wrapper follows *)
Lemma deflate_tail_finish_eq' : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1,
    if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0
    then (if negb (ds_pending (flush_block_only t 1) =? 0) || negb (ds_wrap (flush_block_only t 1) =? 0)
          then finish_started else finish_done)
    else finish_done).
Proof.
  intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta.
  destruct (_ =? 0); [destruct (_ || _)|]; reflexivity.
Qed.

Lemma st_tally_hi : forall s, 3 <= ds_match_length s -> st_tally s = st_dist s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [reflexivity| lia]. Qed.

Lemma st_tally_lo : forall s, ds_match_length s < 3 -> st_tally s = st_lit s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [lia| reflexivity]. Qed.

Section FASTG.
Variables (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.
Hypothesis HTFBLK : tr_flush_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HFBA : fast_fbA_stmtG.
Hypothesis HFBB : fast_fbB_stmtG.
Hypothesis HFBC : fast_fbC_stmtG.
Hypothesis HFILL : fast_fill_stmtG.
Hypothesis HHASH : fast_hash_stmtG.
Hypothesis HMTEST : fast_mtest_stmtG.
Hypothesis HLM : fast_lm_stmtG.
Hypothesis HLIT : fast_lit_stmtG.
Hypothesis HAEXIT : fast_aexit_stmtG.
Hypothesis HTAIL1 : fast_tail1_stmtG.
Hypothesis HSYMC : fast_symC_stmtG.
Hypothesis HFINB : fast_finB14_stmtG.  (* mmap-port fb14: the 1.4-model arm *)
Hypothesis HFINC : fast_finC_stmtG.
Hypothesis HDIST : fast_dist_stmtG.

Local Notation FKq := (FKG L WS HS LB flush rest0 lo r F fc me).
Local Notation FKr := (FKretG L WS HS LB flush rest0 lo r F fc me).
Local Notation FKA := (FKAG L WS HS LB flush rest0 lo r F fc me).
Local Notation FKD := (FKDG L WS HS LB flush rest0 lo r F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUTf : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma fast_siteA : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgG inp WS HS LB X7 -> flush_ok X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> FKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> FKq Q Z_FAST_HEAD (flush_block_only X7 0)) ->
  FKA Q X7.
Proof.
  intros Q X7 C FOK RM K0 K1. pose proof (SCFGgG_fbo _ _ _ _ _ _ C FOK) as CF.
  unfold FKAG. intros until m'. intros SI.
  eapply (HFBA L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q X7); [exact SI| exact FOK| exact (gaout _ _ _ _ _ C)| exact (room_OUTf _ RM)|].
  apply (HAEXIT L WS HS LB flush inp rest0 lo r F fc me CTX Q (flush_block_only X7 0)); [exact (gaout _ _ _ _ _ CF)| exact K0| exact K1].
Qed.

Lemma fast_tallyg : forall (Q : machine_state -> Prop) (s3 : deflate_state),
  SCFGgG inp WS HS LB s3 -> tally_ok WS s3 -> ROOM (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3)))) ->
  (snd (st_bflush (fst (st_tally s3)) (snd (st_tally s3))) = LCont -> FKq Q Z_FAST_HEAD (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3))))) ->
  (forall bs, snd (st_bflush (fst (st_tally s3)) (snd (st_tally s3))) = LRet bs -> FKr Q (bs_code bs) (fst (st_bflush (fst (st_tally s3)) (snd (st_tally s3))))) ->
  (3 <= ds_match_length s3 -> FKD Q s3) /\ (ds_match_length s3 < 3 -> FKq Q Z_FAST_LIT s3).
Proof.
  intros Q s3 C (SV & RLA & DOK & RLA7 & FOK) RM KC KR.
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie].
  assert (BF : forall X7, fst (st_tally s3) = X7 -> SCFGgG inp WS HS LB X7 ->
    (snd (st_tally s3) = false -> FKq Q Z_FAST_HEAD X7) /\ (snd (st_tally s3) = true -> FKA Q X7)).
  { intros X7 E7 C7. rewrite E7 in RM, KC, KR, FOK. split.
    - intros B. rewrite B, st_bflush_false, fst_prf, snd_prf in KC. exact (KC eq_refl).
    - intros B. specialize (FOK B). rewrite B, st_bflush_true' in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
      apply fast_siteA; [exact C7| exact FOK| exact RM| |].
      + intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      + intros A0. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl). }
  split.
  -
    intros ML3. rewrite (st_tally_hi s3 ML3) in BF.
    destruct (BF (fst (st_dist s3)) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_st_dist s3) C)) as [B0 B1].
    apply (HDIST L WS HS LB flush inp rest0 lo r F fc me CTX Q s3 SV ML3 (DOK ltac:(unfold MIN_MATCH; lia)) RLA B0 B1).
  -
    intros ML2. rewrite (st_tally_lo s3 ML2), tally_lit_eq in BF.
    destruct (BF (tlit1 s3) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 s3) C)) as [B0 B1]. rewrite snd_prf in B0, B1.
    unfold FKG. intros until m'. intros SI.
    eapply (HLIT L WS HS LB flush inp rest0 lo r F fc me CTX Q s3); [exact SI| exact SV| lia| |].
    + intros NE. apply B0. apply Z.eqb_neq. exact NE.
    + intros EQ. apply B1. apply Z.eqb_eq. exact EQ.
Qed.

Lemma fast_tripg : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> trip_ok WS HS X flush -> ROOM (fst (st_body X flush)) ->
  (snd (st_body X flush) = LCont -> FKq Q Z_FAST_HEAD (fst (st_body X flush))) ->
  (snd (st_body X flush) = LBreak -> FKq Q Z_FAST_TAIL (fst (st_body X flush))) ->
  (forall bs, snd (st_body X flush) = LRet bs -> FKr Q (bs_code bs) (fst (st_body X flush))) ->
  FKq Q Z_FAST_HEAD X.
Proof.
  intros Q X C TOK RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (fill_framegG inp WS HS LB X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie].
  eapply (HFILL L WS HS LB flush inp rest0 lo r F fc me CTX HFW Q X TOK HFL Cain Ctie).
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
    destruct (hash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & TOK7).
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_ins_str X1 (ds_strstart X1)) CF1) as C2.
    apply (HHASH L WS HS LB flush inp rest0 lo r F fc me CTX Q X1 SV1 LA3).
    +
      intros LMF. rewrite (st_match_false _ _ LMF) in RM, KC, KR, TOK7.
      destruct (fast_tallyg Q _ C2 TOK7 RM KC KR) as [KD KL].
      apply (HMTEST L WS HS LB flush inp rest0 lo r F fc me CTX); [| exact KD| exact KL].
      destruct TOK7 as (SV2 & _). exact (ti_ml _ SV2).
    +
      intros LMT. rewrite (st_match_true _ _ LMT) in RM, KC, KR, TOK7.
      assert (C3 : SCFGgG inp WS HS LB (set_match_length (fst (longest_match (ins_str X1 (ds_strstart X1)) (hash_hh X1))) (snd (longest_match (ins_str X1 (ds_strstart X1)) (hash_hh X1))))).
      { destruct (longest_match_ms (ins_str X1 (ds_strstart X1)) (hash_hh X1)) as (ms & E). rewrite E. refine (SCFGgG_SF _ _ _ _ _ _ _ C2). reflexivity. }
      destruct (fast_tallyg Q _ C3 TOK7 RM KC KR) as [KD KL].
      apply (HLM L WS HS LB flush inp rest0 lo r F fc me CTX Q _ _ (LMOK LMT)).
      * intros ML3. apply KD. exact ML3.
      * intros ML2. apply KL. exact ML2.
  -
    intros X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_lo X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1. rewrite fst_prf in CF1. rewrite fst_prf, snd_prf in HOK.
    destruct (hash_ok_lo _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & TOK7).
    destruct (fast_tallyg Q _ CF1 TOK7 RM KC KR) as [KD KL].
    apply (HMTEST L WS HS LB flush inp rest0 lo r F fc me CTX); [exact (ti_ml _ SV1)| exact KD| exact KL].
Qed.

Lemma fast_tailallg : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgG inp WS HS LB X1 -> tail_ok WS X1 flush -> ROOM (fst (fast_tailres X1 flush)) ->
  FKr Q (bs_code (snd (fast_tailres X1 flush))) (fst (fast_tailres X1 flush)) ->
  FKq Q Z_FAST_TAIL X1.
Proof.
  intros Q X1 C (RSS & RSN & FOK & FOKD) RM KR.
  pose proof (SCFGgG_tail_st _ _ _ _ _ C) as CT.
  assert (CT3 : ds_lit_bufsize (tail_st X1) = LB /\ ds_w_size (tail_st X1) = WS /\ 0 <= cs_avail_out (ds_strm (tail_st X1)) < 2^31)
    by (split; [exact (glbs _ _ _ _ _ CT)| split; [exact (gws _ _ _ _ _ CT)| exact (gaout _ _ _ _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold fast_tailres in RM, KR.
  apply (HTAIL1 L WS HS LB flush inp rest0 lo r F fc me CTX Q X1); [lia| exact HFL| |].
  -
    intros HF. specialize (FOK HF).
    replace (deflate_tail (tail_st X1) flush) with (deflate_tail (tail_st X1) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eq' in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    intros until m'. intros SI.
    eapply (HFBB L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOK| exact CT3| exact (room_OUTf _ RM)|].
    pose proof (SCFGgG_fbo _ _ _ _ _ _ CT FOK) as CF.
    apply (HFINB L WS HS LB flush inp rest0 lo r F fc me CTX Q (flush_block_only (tail_st X1) 1));
      [exact (gaout _ _ _ _ _ (SCFGgG_fbo _ _ _ _ _ _ CT FOK))| exact (fbo_pendingG (tail_st X1) 1 FOK CT3)| pose proof (W5G.P.Zg_slow_frameG.g_wrng _ _ _ _ _ CF); lia|
       destruct (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 1)) =? 0), (ds_pending (flush_block_only (tail_st X1) 1) =? 0),
         (ds_wrap (flush_block_only (tail_st X1) 1) =? 0); exact KR].
  -
    intros NF. rewrite (deflate_tail_nf_eq (tail_st X1) flush NF) in RM, KR.
    apply (HSYMC L WS HS LB flush inp rest0 lo r F fc me CTX Q _); [cbn [ds_sym_next tail_st set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (tail_st X1) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite fst_prf, snd_prf in KR. exact KR.
    + intros S1. specialize (FOKD NF S1). replace (ds_sym_next (tail_st X1) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
      intros until m'. intros SI.
      eapply (HFBC L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q); [exact SI| exact FOKD| exact CT3| exact (room_OUTf _ RM)|].
      apply (HFINC L WS HS LB flush inp rest0 lo r F fc me CTX Q (flush_block_only (tail_st X1) 0));
        [exact (gaout _ _ _ _ _ (SCFGgG_fbo _ _ _ _ _ _ CT FOKD))| destruct (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 0)) =? 0); exact KR].
Qed.

Lemma fast_loopg : forall (f : nat) (X : deflate_state),
  SCFGgG inp WS HS LB X -> loop_ok WS HS f X flush -> ftail_safeG WS flush f X -> ROOM (fst (fast_res flush f X)) ->
  FKq (slow_post_genG r F fc L WS HS LB (fst (fast_res flush f X)) (bs_code (snd (fast_res flush f X))) inp rest0 lo me) Z_FAST_HEAD X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HFW HTFBLK HTFB HFL HFBA HFBB HFBC HFILL HHASH HMTEST HLM HLIT HAEXIT HTAIL1 HSYMC HFINB HFINC HDIST.
  induction f as [|f IH]; intros X C LOK TS RM; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite ftail_safe_SG in TS.
  destruct (fbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  rewrite fast_res_S in RM |- *.
  remember (snd (st_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply fast_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_fresG inp WS HS LB flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply fast_tripg; [exact C| exact TOK| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_ftailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _. apply fast_tailallg; [exact C'| exact TS| exact RM|]. apply (fast_epiG L WS HS LB flush inp rest0 lo r F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf. rewrite fst_prf in RM.
    apply fast_tripg; [exact C| exact TOK| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (fast_epiG L WS HS LB flush inp rest0 lo r F fc me CTX).
Qed.
End FASTG.

Lemma deflate_fast_specgG_of : fast_fbA_stmtG -> fast_fbB_stmtG -> fast_fbC_stmtG -> fast_fill_stmtG -> fast_hash_stmtG -> fast_mtest_stmtG -> fast_lm_stmtG -> fast_lit_stmtG -> fast_aexit_stmtG -> fast_tail1_stmtG -> fast_symC_stmtG -> fast_finB14_stmtG -> fast_finC_stmtG -> fast_dist_stmtG -> deflate_fast_specG_stmt.
Proof.
  intros HFBA HFBB HFBC HFILL HHASH HMTEST HLM HLIT HAEXIT HTAIL1 HSYMC HFINB HFINC HDIST.
  unfold deflate_fast_specG_stmt. intros HFW HTFBLK HTFB. unfold deflate_fast_stmtgG.
  intros L WS HS LB d flush inp rest0 lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  intros DR SZ DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WRNG AIN AOUT ROOM -> ->.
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
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  carve_frame 128%nat STK.
  (* 1.4: 34 prologue instructions; the last store is sd a4,8(sp) (28th); sp+0 is never written *)
  do 28 zs. name_mem mP.

  (* 1.4: _length_code / _dist_code are file-static, addressed pc-relative: no GOT reads *)
  do 6 zs.
  change (wz 0x11c88) with (wz Z_LENGTH_CODE). change (wz 0x11a88) with (wz Z_DIST_CODE).
  assert (RM0 : Box (OUT (fst (fast_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_fresG inp WS HS LB flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : FINVG L WS HS LB flush rest0 lo r m d mP).
  { split.
    { apply (DREPG_agree m mP L d DR).
      - eapply ag_blocksG_munch; [exact LAY0| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact (conj SZw (conj SZh SZl))|].
    split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (fast_loopg L WS HS LB flush inp rest0 lo r F fc m CTX HFW HTFBLK HTFB HFL HFBA HFBB HFBC HFILL HHASH HMTEST HLM HLIT HAEXIT HTAIL1 HSYMC HFINB HFINC HDIST (lz_fuel d) d C LOK TSAFE RM0). exact SI. }
  intros ms' P. unfold deflate_fast_postG. rewrite deflate_fast_res. exact P.
Qed.
