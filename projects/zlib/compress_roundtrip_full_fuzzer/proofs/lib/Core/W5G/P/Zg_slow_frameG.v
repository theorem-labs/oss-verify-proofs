(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_slow_frameG.v md5
  ; wrap-2 edits merged from live W5G/P/Zg_slow_frame.v md5                                  (base W5U/U/Zg_slow_frame.v
  md5                                 ); module paths of live W5G's and this set's modules moved to W5G (
  ) *)
(** * W5R.P.Zg_slow_frameG — P/Zg_slow_frame at every deflateInit2 geometry (mmap-port,           ; geometry pin,
      kit gap for the deflate_slow family; beside P/Zg_slow_frame, which is unchanged)

    [SCFGgG inp WS HS LB s] is [SCFGg] with the state's sizes at [WS HS LB]; the frame lemmas are P/Zg_slow_frame's,
    with the model predicates at [WS HS] ([sdec_ok WS], [fw_wf WS HS], [strip_ok WS HS], [sloop_ok WS HS]).  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5U/U/Zg_slow_frame.v (md5
  ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_slow_frame.v md5                                  (base
  W5U/U/Zg_slow_frame.v md5                                 ); the W5G modules' paths moved to W5G (                   )
  *)
(* w5-carry r2 (unit-d): P/Zg_slow_frame.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model
  ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.RefDeflSafeLW ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeI2
  ubsan_halts.Z.RefDeflateDictM ubsan_halts.Z.BoundFw ubsan_halts.Z.BoundSlow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record SCFGgG (inp : list Z) (WS HS LB : Z) (s : deflate_state) : Prop := mkSCFGgG {
  gg_ws : ds_w_size s = WS;
  gg_hs : ds_hash_size s = HS;
  gg_lbs : ds_lit_bufsize s = LB;

  g_wrng : - 2 <= ds_wrap s <= 2;  (* 1.4 (zl14-cmp): FLUSH_BLOCK's finish test reads wrap; compress2 runs with wrap 1 *)
  gg_ai : cs_avail_in (ds_strm s) < 2^31;
  gg_aout : 0 <= cs_avail_out (ds_strm s) < 2^31;
  gg_tie : din_tieP inp s }.

Lemma SCFGg_G : forall inp s, SCFGg inp s -> SCFGgG inp 32768 32768 16384 s.
Proof. intros inp s []. constructor; assumption. Qed.

Lemma SCFGgG_SF : forall inp WS HS LB s s', SF s' = SF s -> SCFGgG inp WS HS LB s -> SCFGgG inp WS HS LB s'.
Proof.
  intros inp WS HS LB s s' E [H1 H2 H3 H9 H6 H7 H8]. unfold SF in E.
  assert (E1 : ds_w_size s' = ds_w_size s) by congruence. assert (E2 : ds_hash_size s' = ds_hash_size s) by congruence.
  assert (E3 : ds_lit_bufsize s' = ds_lit_bufsize s) by congruence.
  assert (E5 : ds_wrap s' = ds_wrap s) by congruence. assert (E6 : ds_strm s' = ds_strm s) by congruence.
  constructor; unfold din_tieP in *; [rewrite E1| rewrite E2| rewrite E3| rewrite E5| rewrite E6| rewrite E6| rewrite E6]; assumption.
Qed.

Lemma SCFGgG_fill : forall inp WS HS LB s, SCFGgG inp WS HS LB s -> 0 <= cs_avail_in (ds_strm s) ->
  SCFGgG inp WS HS LB (fill_window s) /\ OUT (fill_window s) = OUT s.
Proof.
  intros inp WS HS LB s [H1 H2 H3 H9 H6 H7 H8] H0.
  pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R.
  pose proof (fwG_fill_window s) as G. unfold fwG in G.
  pose proof (fill_window_keep s) as K. unfold fw_keep in K.
  destruct (fill_window_LA s ltac:(unfold AI; lia)) as [_ A]. unfold AI in A.
  assert (E1 : ds_w_size (fill_window s) = ds_w_size s) by congruence.
  assert (E2 : ds_hash_size (fill_window s) = ds_hash_size s) by congruence.
  assert (E3 : ds_lit_bufsize (fill_window s) = ds_lit_bufsize s) by (decompose [and] K; assumption).
  assert (E5 : ds_wrap (fill_window s) = ds_wrap s) by congruence.
  assert (E6 : cs_input (ds_strm (fill_window s)) = cs_input (ds_strm s)) by congruence.
  assert (E7 : cs_avail_out (ds_strm (fill_window s)) = cs_avail_out (ds_strm s)) by (decompose [and] K; assumption).
  assert (E8 : cs_out_rev (ds_strm (fill_window s)) = cs_out_rev (ds_strm s)) by (decompose [and] K; assumption).
  split; [|unfold OUT; rewrite E8; reflexivity].
  constructor; unfold din_tieP in *; rewrite ?E1, ?E2, ?E3, ?E5, ?E6, ?E7; try assumption; try lia.
Qed.

Lemma SCFGgG_fbo : forall inp WS HS LB X last, SCFGgG inp WS HS LB X -> flush_ok X last ->
  SCFGgG inp WS HS LB (flush_block_only X last).
Proof.
  intros inp WS HS LB X last [H1 H2 H3 H9 H6 H7 H8] F.
  pose proof (PF_fields _ _ (PF_fbo X last)) as ((_ & _ & _ & _ & _ & _) & (_ & Ei & _ & _ & _ & _ & _ & Ew) & (_ & Elb & _ & _ & Ehs & _) & (_ & _ & _ & _ & _ & _ & _ & _ & EK)).
  destruct (KV_fields _ _ EK) as (Ews & _).
  destruct (fbo_strm_keep X last) as [Ein Eain].
  pose proof (fbo_avail_outG X last F H7) as RA.
  constructor; unfold din_tieP in *; rewrite ?Ews, ?Ehs, ?Elb, ?Ei, ?Ew, ?Ein, ?Eain; try assumption; lia.
Qed.

Lemma decide_framegG : forall inp WS HS LB X4, SCFGgG inp WS HS LB X4 -> sdec_ok WS X4 ->
  SCFGgG inp WS HS LB (fst (st_decide X4)) /\ (OUT X4 <= OUT (fst (st_decide X4)))%nat.
Proof.
  intros inp WS HS LB X4 C (SV & RLA & D). unfold st_decide. destruct (dist_cond X4) eqn:DC.
  - destruct D as (_ & _ & _ & _ & FOK). rewrite st_bflush_fst.
    pose proof (SF_st_sdist' X4) as E. pose proof (SCFGgG_SF _ _ _ _ _ _ E C) as C'. pose proof (OUT_SF _ _ E) as O'.
    destruct (snd (st_sdist X4)).
    + split; [apply SCFGgG_fbo; [exact C'| exact (FOK eq_refl)]|]. rewrite <- O'. apply fbo_out_mono.
    + split; [exact C'| rewrite O'; apply le_n].
  - destruct (negb (ds_match_available X4 =? 0)).
    + rewrite st_slit_eq. cbv zeta. cbn [fst]. destruct D as (_ & FOK & _).
      pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_slit1 X4) C) as C1. pose proof (OUT_SF _ _ (SF_slit1 X4)) as O1.
      destruct (ds_sym_next X4 + 3 =? ds_sym_end X4).
      * split; [apply (SCFGgG_SF _ _ _ _ _ _ (SF_ltail_st _)); apply SCFGgG_fbo; [exact C1| exact (FOK eq_refl)]|].
        rewrite (OUT_SF _ _ (SF_ltail_st _)), <- O1. apply fbo_out_mono.
      * split; [apply (SCFGgG_SF _ _ _ _ _ _ (SF_ltail_st _)); exact C1|]. rewrite (OUT_SF _ _ (SF_ltail_st _)), O1. apply le_n.
    + rewrite st_avail_eq. cbn [fst]. split; [apply (SCFGgG_SF _ _ _ _ _ _ (SF_avail0_st _)); exact C|].
      rewrite (OUT_SF _ _ (SF_avail0_st _)). apply le_n.
Qed.

Lemma fill_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf WS HS X) ->
  SCFGgG inp WS HS LB (fst (st_fill X flush)) /\ OUT (fst (st_fill X flush)) = OUT X.
Proof.
  intros inp WS HS LB X flush C FW. unfold st_fill.
  destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [LT|GE]; [|split; [exact C| reflexivity]].
  destruct (SCFGgG_fill inp WS HS LB X C (proj1 (wf_ai _ _ _ (FW LT)))) as [C' O']. cbv zeta.
  destruct (_ && _); [split; assumption|]. destruct (_ =? 0); split; assumption.
Qed.

Lemma sbody_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> strip_ok WS HS X flush ->
  SCFGgG inp WS HS LB (fst (st_sbody X flush)) /\ (OUT X <= OUT (fst (st_sbody X flush)))%nat.
Proof.
  intros inp WS HS LB X flush C (_ & FW & _ & HOK). destruct (fill_framegG inp WS HS LB X flush C FW) as [C1 O1]. unfold st_sbody.
  destruct (snd (st_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (st_fill X flush)) in *. clearbody X1.
  destruct (Z_lt_le_dec (ds_lookahead X1) 3) as [LO|HI].
  - rewrite (st_srest_lo X1 LO). destruct (shash_ok_lo _ _ HOK LO) as (_ & _ & _ & DOK).
    assert (E : SF (st_lm (prev_st X1) 0) = SF X1) by (rewrite SF_st_lm; apply SF_prev_st).
    destruct (decide_framegG inp WS HS LB _ (SCFGgG_SF _ _ _ _ _ _ E C1) DOK) as [C4 O4]. split; [exact C4|].
    rewrite <- (OUT_SF _ _ E). exact O4.
  - rewrite (st_srest_hi X1 HI). destruct (shash_ok_hi _ _ HOK HI) as (_ & _ & _ & DOK).
    assert (E : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    destruct (decide_framegG inp WS HS LB _ (SCFGgG_SF _ _ _ _ _ _ E C1) DOK) as [C4 O4]. split; [exact C4|].
    rewrite <- (OUT_SF _ _ E). exact O4.
Qed.

Lemma OUT_resgG : forall inp WS HS LB flush f X, SCFGgG inp WS HS LB X -> sloop_ok WS HS f X flush ->
  (OUT X <= OUT (fst (slow_res flush f X)))%nat.
Proof.
  intros inp WS HS LB flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite slow_res_S.
  destruct (sbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  destruct (snd (st_sbody X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_tailres].
  - exact O'.
Qed.

(** U/Z_slow_frame's [tail_safe] at the window size [WS]. *)
Definition tail_safeG (WS flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_slow_loop f X flush) with Some _ => True | None => stail_ok WS (fst (deflate_slow_loop f X flush)) flush end.

Lemma tail_safe_G : forall flush f X, tail_safe flush f X <-> tail_safeG 32768 flush f X.
Proof. reflexivity. Qed.

Lemma tail_safe_SG : forall WS flush f X,
  tail_safeG WS flush (S f) X = match snd (st_sbody X flush) with
                                | LCont => tail_safeG WS flush f (fst (st_sbody X flush))
                                | LBreak => stail_ok WS (fst (st_sbody X flush)) flush
                                | LRet bs => True
                                end.
Proof. intros WS flush f X. unfold tail_safeG. rewrite sloop_step'. destruct (snd (st_sbody X flush)); reflexivity. Qed.
