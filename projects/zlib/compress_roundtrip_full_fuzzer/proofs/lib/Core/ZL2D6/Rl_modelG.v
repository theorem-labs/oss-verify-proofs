(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Rl_modelG — deflate_rle's model facts at every deflateInit2 geometry (            ,           ; D6 at
    every geometry)

    Live ZL2D6.Rl_model (md5                                 ) keeps every geometry-free piece ([rle_res],
    [rl_loop_step], [rle_res_S], [rle_body_eq], [SF_rl_scan], [SF_rl_tally], ...), Required and used as they are.
    This file restates its geometry-bearing ones over [WS HS LB]: [rtail_safeG] (the tail check at [WS]),
    [rle_safe_openG], and the frame facts over W5G's [SCFGgG] ([rl_fill_framegG], [rbody_framegG], [OUT_rresG]).  The
    proofs are live Rl_model's, text for text.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition rtail_safeG (WS flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => hr_tail_ok WS (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_safe_G : forall flush f X, rtail_safe flush f X <-> rtail_safeG 32768 flush f X.
Proof. intros. unfold rtail_safe, rtail_safeG. tauto. Qed.

Lemma rtail_safe_SG : forall WS flush f X,
  rtail_safeG WS flush (S f) X = match snd (deflate_rle_body X flush) with
                                 | LCont => rtail_safeG WS flush f (fst (deflate_rle_body X flush))
                                 | LBreak => hr_tail_ok WS (fst (deflate_rle_body X flush)) flush
                                 | LRet bs => True
                                 end.
Proof. intros WS flush f X. unfold rtail_safeG. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Lemma rle_safe_openG : forall WS HS d flush, rle_safe d flush -> ds_w_size d = WS -> ds_hash_size d = HS ->
  RefDeflFast1.DWF d /\ rle_loop_ok WS HS (lz_fuel d) d flush /\ rtail_safeG WS flush (lz_fuel d) d.
Proof. intros WS HS d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

Lemma rl_fill_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> (ds_lookahead X <= MAX_MATCH -> fw_wf WS HS X) ->
  SCFGgG inp WS HS LB (fst (rl_fill X flush)) /\ OUT (fst (rl_fill X flush)) = OUT X.
Proof.
  intros inp WS HS LB X flush C FW. unfold rl_fill.
  destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGgG_fill inp WS HS LB X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; split; assumption.
Qed.

Lemma rbody_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> rle_trip_ok WS HS X flush ->
  SCFGgG inp WS HS LB (fst (deflate_rle_body X flush)) /\ (OUT X <= OUT (fst (deflate_rle_body X flush)))%nat.
Proof.
  intros inp WS HS LB X flush C (_ & FW & _ & HOK). destruct (rl_fill_framegG inp WS HS LB X flush C FW) as [C1 O1]. rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (rl_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & _ & _ & _ & FOK).
  pose proof (SF_rl_scan X1) as E2. pose proof (SF_rl_tally (rl_scan X1)) as E7.
  set (X7 := fst (rl_tally (rl_scan X1))) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E2).
  pose proof (SCFGgG_SF _ _ _ _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (rl_tally (rl_scan X1))).
  - split; [apply SCFGgG_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma OUT_rresG : forall inp WS HS LB flush f X, SCFGgG inp WS HS LB X -> rle_loop_ok WS HS f X flush ->
  (OUT X <= OUT (fst (rle_res flush f X)))%nat.
Proof.
  intros inp WS HS LB flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rle_res_S.
  destruct (rbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  destruct (snd (deflate_rle_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
