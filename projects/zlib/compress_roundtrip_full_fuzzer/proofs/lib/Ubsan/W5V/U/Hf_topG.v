(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_topG — deflate_huff closed at every deflateInit2 geometry on the UBSan round-trip image (       
                , roots step 2; the U twin of plain              's [deflate_huff_specgG]).

    ONE unit, the closing theorem; helper lemmas are the prover's (in this file, before it).  Its parts:
    - the U huff walks at G (all frozen): [Hf_kitG] / [Hf_kit2G] (kit, epilogue), [Hf_fillG.huff_fillG] (head and
      fill, with block_start's range), [Hf_litG.huff_litG], [Hf_fbG.huff_fbAG] / [fbBG] / [fbCG] (the flush sites,
      with [fb_entry]), [Hf_tailG] (tail, symbol check, finish arms);
    - the loop / trip / tail composition: plain [ZL2D6/Hf_topG] (huff_siteAG, huff_tripgG, huff_tailallgG,
      huff_loopgG over the pure ZL2D6.Hf_modelG / Hf_safeG); GzUW [UW_Hf_top] (w5u/guw1, RT addresses) shows how the
      U-only facts ride along: [hbs_ok] gives each trip's and fill's [bs_rng], [huff_fe] gives each flush site's
      [fb_entry] (its [hloop_fe] / [htrip_fe] / [htail_fe] parts, GzUW.UW_Hf_fe);
    - the U callee contracts: fill_window at every wrap ([W5H.U.Z_defl_ifaceGw.fill_window_stmtgG]; deflate_huff has
      no wrap premise, as plain's), _tr_flush_block in its fb_entry form ([Z_trees_ifaceGE.tr_flush_block_stmtEG],
      the U lineage's), _tr_flush_bits.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.U_fe_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kit2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_fbG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_tailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5G.P.Zg_fb14G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** plain ZL2D6/Hf_topG's pure helpers, word for word (Rl_topG uses them too) *)
Lemma hf_bflush_trueG : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

(** mmap-port           , 1.4 MODEL (as plain ZL2D6/Hf_topG): the last block with no room answers finish_started only if
    output is pending or a wrapper follows; otherwise flush_block answers None and deflate_tail finish_done. *)
Lemma hf_tail_finish_eqG : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1,
    if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0
    then (if negb (ds_pending (flush_block_only t 1) =? 0) || negb (ds_wrap (flush_block_only t 1) =? 0) then finish_started else finish_done)
    else finish_done).
Proof.
  intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only t 1)) =? 0), (ds_pending (flush_block_only t 1) =? 0),
    (ds_wrap (flush_block_only t 1) =? 0); reflexivity.
Qed.

(** the pending count after FLUSH_BLOCK's flush_pending is W5G.P.Zg_fb14G.fbo_pendingG (flush_ok is the model's) *)

Lemma hf_fstG : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hf_sndG : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma hu_fill_someG : forall X flush X1 o, hu_fill X flush = (X1, Some o) ->
  o = if flush =? Z_NO_FLUSH then LRet need_more else LBreak.
Proof.
  intros X flush X1 o EF. unfold hu_fill in EF. destruct (ds_lookahead X =? 0); [|discriminate]. cbv zeta in EF.
  destruct (ds_lookahead (fill_window X) =? 0); [|discriminate].
  destruct (flush =? Z_NO_FLUSH); injection EF as _ E2; subst o; reflexivity.
Qed.

Section HUFFG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.fill_window_stmtgG.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : 0 <= flush <= 5.

Local Notation HKq := (HKG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation HKr := (HKretG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Lemma room_OUThG : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma huff_siteAG : forall (Q : machine_state -> Prop) (X7 : deflate_state),
  SCFGgG inp WS HS LB X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> HKr Q 0 (flush_block_only X7 0)) ->
  (cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> HKq Q Z_HUFF_HEAD (flush_block_only X7 0)) ->
  HKAG L WS HS LB flush rest0 lo r fj F fc me Q X7.
Proof.
  intros Q X7 C FOK FE RM K0 K1. pose proof (SCFGgG_fbo _ _ _ _ _ _ C FOK) as CF.
  apply (huff_fbAG L WS HS LB flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q X7); [exact FOK| exact FE| exact (gg_aout _ _ _ _ _ C)| exact (room_OUThG _ RM)|].
  apply (huff_aexitG L WS HS LB flush inp rest0 lo r fj F fc me CTX); [exact (gg_aout _ _ _ _ _ CF)| exact K0| exact K1].
Qed.

Lemma huff_tripgG : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> huff_trip_ok WS HS X flush -> htrip_fe X flush -> bs_rng X -> ROOM (fst (deflate_huff_body X flush)) ->
  (snd (deflate_huff_body X flush) = LCont -> HKq Q Z_HUFF_HEAD (fst (deflate_huff_body X flush))) ->
  (snd (deflate_huff_body X flush) = LBreak -> flush <> Z_NO_FLUSH -> HKq Q Z_HUFF_TAIL (fst (deflate_huff_body X flush))) ->
  (forall bs, snd (deflate_huff_body X flush) = LRet bs -> HKr Q (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKq Q Z_HUFF_HEAD X.
Proof.
  intros Q X C TOK HFE BSB RM KC KB KR. pose proof TOK as (_ & FW & _ & HOK).
  destruct (hu_fill_framegG inp WS HS LB X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cwrng Cain Caout Ctie]. (* 1.4 model: W5G's SCFGgG keeps g_wrng (as plain ZL2D6/Hf_topG) *)
  apply (huff_fillG L WS HS LB flush inp rest0 lo r fj F fc me CTX HFW Q X TOK HFL Cain Ctie BSB).
  -
    intros X1 o EF. pose proof (hu_fill_someG X flush X1 o EF) as EO.
    assert (ES : deflate_huff_body X flush = (X1, o)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KR, KB. cbn [fst snd] in KR, KB.
    destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F0|F0]; subst o.
    + apply (huff_tailG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X1 HFL).
      * intros _. exact (KR need_more eq_refl).
      * intros FF. exfalso. unfold Z_NO_FLUSH, Z_FINISH in *. lia.
      * intros NF. exfalso. unfold Z_NO_FLUSH in *. lia.
    + exact (KB eq_refl F0).
  -
    intros X1 EF.
    assert (ES : deflate_huff_body X flush = st_bflush (fst (st_lit (set_match_length X1 0))) (snd (st_lit (set_match_length X1 0))))
      by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    unfold htrip_fe in HFE. rewrite EF in HOK, CF1, HFE. cbn [fst snd] in HOK, CF1, HFE. specialize (HOK eq_refl). specialize (HFE eq_refl). cbv zeta in HOK, HFE.
    destruct HOK as (SV1 & RLA1 & FOK).
    change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1) in RLA1.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) (SCFGgG_set_ml inp WS HS LB X1 0 CF1)) as C7.
    (* the literal's state stays a variable Y7 (= tlit1 (set_match_length X1 0)) from here on *)
    pose proof (tally_lit_eq (set_match_length X1 0)) as EL.
    remember (st_lit (set_match_length X1 0)) as P7 eqn:EP. destruct P7 as [Y7 b7]. injection EL as E7 Eb. subst b7. clear EP.
    cbn [fst snd] in RM, KC, KR, FOK, HFE. rewrite <- E7 in C7.
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK, HFE.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK, HFE.
    apply (huff_litG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X1 SV1 ltac:(lia) (gg_ws _ _ _ _ _ CF1) (gg_lbs _ _ _ _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      exact (KC eq_refl).
    + intros EQ. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK, HFE by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). specialize (HFE eq_refl). rewrite hf_bflush_trueG in RM, KC, KR. rewrite hf_fstG in RM, KC, KR. rewrite hf_sndG in KC, KR.
      apply huff_siteAG; [exact C7| exact FOK| exact HFE| exact RM| |].
      * intros A0. rewrite A0 in KR. exact (KR need_more eq_refl).
      * intros A0. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        exact (KC eq_refl).
Qed.

Lemma huff_tailallgG : forall (Q : machine_state -> Prop) (X1 : deflate_state),
  SCFGgG inp WS HS LB X1 -> flush <> Z_NO_FLUSH -> hr_tail_ok WS X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  HKr Q (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush)) ->
  HKq Q Z_HUFF_TAIL X1.
Proof.
  intros Q X1 C NF0 (RSS & RSN & FOK & FOKD) (FE1 & FE0) RM KR.
  pose proof (SCFGgG_set_insert inp WS HS LB X1 0 C) as CT.
  assert (CT3 : ds_lit_bufsize (set_insert X1 0) = LB /\ ds_w_size (set_insert X1 0) = WS /\ 0 <= cs_avail_out (ds_strm (set_insert X1 0)) < 2^31)
    by (split; [exact (gg_lbs _ _ _ _ _ CT)| split; [exact (gg_ws _ _ _ _ _ CT)| exact (gg_aout _ _ _ _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  unfold huff_tailres in RM, KR.
  apply (huff_tailG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X1 HFL).
  - intros F0. exfalso. unfold Z_NO_FLUSH in NF0. lia.
  -
    intros HF. specialize (FOK HF). specialize (FE1 HF).
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (rewrite HF; reflexivity).
    rewrite hf_tail_finish_eqG in RM, KR. rewrite hf_fstG in RM, KR. rewrite hf_sndG in KR.
    apply (huff_fbBG L WS HS LB flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact FOK| exact FE1| exact CT3| exact (room_OUThG _ RM)|].
    pose proof (SCFGgG_fbo _ _ _ _ _ _ CT FOK) as CF.
    apply (huff_finB14G L WS HS LB flush inp rest0 lo r fj F fc me CTX); [| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5G.P.Zg_fb14G.fbo_pendingG (set_insert X1 0) 1 FOK
      CT3)| pose proof (g_wrng _ _ _ _ _ CF); lia|].
    2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0),
          (negb (ds_pending (flush_block_only (set_insert X1 0) 1) =? 0) || negb (ds_wrap (flush_block_only (set_insert X1 0) 1) =? 0)); exact KR. }
    pose proof (fbo_avail_outG (set_insert X1 0) 1 FOK CT3). lia.
  -
    intros _ NF. rewrite (deflate_tail_nf_eq (set_insert X1 0) flush NF) in RM, KR.
    apply (huff_symCG L WS HS LB flush inp rest0 lo r fj F fc me CTX); [cbn [ds_sym_next set_insert]; clear - RSN; lia| |].
    + intros S0. replace (ds_sym_next (set_insert X1 0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; exact S0). cbn [negb] in KR.
      rewrite hf_fstG, hf_sndG in KR. exact KR.
    + intros S1. specialize (FOKD NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      specialize (FE0 NF ltac:(cbn [ds_sym_next set_insert] in S1; exact S1)).
      replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; exact S1). cbn [negb] in RM, KR.
      rewrite hf_fstG in RM, KR. rewrite hf_sndG in KR.
      apply (huff_fbCG L WS HS LB flush inp rest0 lo r fj F fc me CTX HTFBLK HTFB Q); [exact FOKD| exact FE0| exact CT3| exact (room_OUThG _ RM)|].
      apply (huff_finCG L WS HS LB flush inp rest0 lo r fj F fc me CTX); [|].
      2:{ destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0); exact KR. }
      pose proof (fbo_avail_outG (set_insert X1 0) 0 FOKD CT3). lia.
Qed.

Lemma huff_loopgG : forall (f : nat) (X : deflate_state),
  SCFGgG inp WS HS LB X -> huff_loop_ok WS HS f X flush -> htail_safeG WS flush f X -> hbs_ok f X flush -> hloop_fe f X flush -> htail_fe flush f X -> ROOM (fst (huff_res flush f X)) ->
  HKq (slow_post_genG r F fc L WS HS LB (fst (huff_res flush f X)) (bs_code (snd (huff_res flush f X))) inp rest0 lo me) Z_HUFF_HEAD X.
Proof using L WS HS LB flush inp rest0 lo r fj F fc me CTX HFW HTFBLK HTFB HFL.
  induction f as [|f IH]; intros X C LOK TS HBS HFE TFE RM; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_SG in TS.
  rewrite hloop_fe_S in HFE. destruct HFE as [HFE0 HFE]. rewrite htail_fe_S in TFE.
  cbn [hbs_ok] in HBS. destruct HBS as (BS0 & _ & HBS).
  destruct (hbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM |- *.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (huff_tripgG); [exact C| exact TOK| exact HFE0| exact BS0| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hresG inp WS HS LB flush f _ C' LOK)| exact RM].
    + intros _. apply IH; assumption.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    apply (huff_tripgG); [exact C| exact TOK| exact HFE0| exact BS0| | | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros E'. rewrite ES in E'. discriminate.
    + intros _ NF. apply huff_tailallgG; [exact C'| exact NF| exact TS| exact TFE| exact RM|]. apply (huff_epiG L WS HS LB flush inp rest0 lo r fj F fc me CTX).
    + intros bs E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fstG, hf_sndG. rewrite hf_fstG in RM.
    apply (huff_tripgG); [exact C| exact TOK| exact HFE0| exact BS0| exact RM| | |].
    + intros E'. rewrite ES in E'. discriminate.
    + intros E'. rewrite ES in E'. discriminate.
    + intros bs' E'. rewrite ES in E'. injection E' as <-. apply (huff_epiG L WS HS LB flush inp rest0 lo r fj F fc me CTX).
Qed.
End HUFFG.

Theorem deflate_huff_specgG :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.fill_window_stmtgG ->
    tr_flush_block_stmtEG ->
  tr_flush_bits_stmtG -> deflate_huff_stmtgG.
Proof.
  intros HFW HTFBLK HTFB. unfold deflate_huff_stmtgG.
  intros until m. intros DR SZ DIN TIE DOUT MI RELRO STK LO SP16 BEL IO SAFE HFL WRNG AIN RAO HBS HFEd ROOM -> ->.
  destruct HFEd as [HLF HTF].
  unfold Z_DEFLATE_HUFF.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (stg_lay _ _ _ _ (proj2 DR)) as LAY.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw & Rgh & Rgl).
  rewrite SZw, SZh, SZl in LAY.
  assert (CTX : slow_ctxG L WS HS LB inp rest0 lo r m) by (constructor; assumption).
  destruct (huff_safe_openG WS HS d flush SAFE SZw SZh) as (DW & LOK & TSAFE).
  assert (C : SCFGgG inp WS HS LB d) by (constructor; assumption).
  rewrite deflate_huff_res in ROOM.
  assert (AS8 : dl_As L mod 8 = 0) by (pose proof (dlay_alignG _ _ _ _ LAY) as (BS & _); pose proof (lgo_s _ _ _ _ LAY) as (_ & BS2 & _); clear - BS BS2; Z.div_mod_to_equations; lia).
  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_HUFF_STACKU, Z_SLOW_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  carve_frame 64%nat STK.
  repeat zs.
  assert (Land7 : Z.land (dl_As L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  do 8 zs. at_pc Z_HUFF_HEAD.
  rewrite (zb_lxor_ones (dl_As L + 212)) by lia.
  name_mem mP.
  set (fj := firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk))))))) in FR.
  assert (RM0 : Box (OUT (fst (huff_res flush (lz_fuel d) d)) <= length rest0)%nat) by (constructor; exact ROOM).
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hresG inp WS HS LB flush (lz_fuel d) d C LOK)| exact ROOM]. }
  assert (SI : HINVG L WS HS LB flush rest0 lo r fj m d mP).
  { split.
    { apply (DREPG_agree m mP L d DR).
      - eapply ag_blocksG_munch; [rewrite SZw, SZh, SZl; exact LAY| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact SZ|]. split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact RMd|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  eapply evt_mono.
  { eapply (huff_loopgG L WS HS LB flush inp rest0 lo r fj F fc m CTX HFW HTFBLK HTFB HFL (lz_fuel d) d C LOK TSAFE HBS HLF HTF RM0). exact SI. }
  intros ms' P. unfold deflate_huff_postG. rewrite deflate_huff_res. exact P.
Qed.
