(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Hf_modelG — deflate_huff's model facts at every deflateInit2 geometry (            ,           ; D6 at
    every geometry)

    Live ZL2D6.Hf_model (md5                                 ) keeps every
    geometry-free piece ([huff_tailres], [huff_res], [hf_loop_step], [huff_res_S], [huff_loop_ok_S], [huff_body_eq],
    [OUT_htailres], ...), Required and used as they are.  This file restates its geometry-bearing ones over
    [WS HS LB]: [htail_safeG] (the tail check at [WS]), [huff_safe_openG], and the frame facts over W5G's [SCFGgG]
    ([SCFGgG_set_insert], [SCFGgG_set_ml], [hu_fill_framegG], [hbody_framegG], [OUT_hresG]).  The proofs are live
    Hf_model's, text for text.  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition htail_safeG (WS flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => hr_tail_ok WS (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_safe_G : forall flush f X, htail_safe flush f X <-> htail_safeG 32768 flush f X.
Proof. intros. unfold htail_safe, htail_safeG. tauto. Qed.

Lemma htail_safe_SG : forall WS flush f X,
  htail_safeG WS flush (S f) X = match snd (deflate_huff_body X flush) with
                                 | LCont => htail_safeG WS flush f (fst (deflate_huff_body X flush))
                                 | LBreak => hr_tail_ok WS (fst (deflate_huff_body X flush)) flush
                                 | LRet bs => True
                                 end.
Proof. intros WS flush f X. unfold htail_safeG. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Lemma huff_safe_openG : forall WS HS d flush, huff_safe d flush -> ds_w_size d = WS -> ds_hash_size d = HS ->
  RefDeflFast1.DWF d /\ huff_loop_ok WS HS (lz_fuel d) d flush /\ htail_safeG WS flush (lz_fuel d) d.
Proof. intros WS HS d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

Lemma SCFGgG_set_insert : forall inp WS HS LB s v, SCFGgG inp WS HS LB s -> SCFGgG inp WS HS LB (set_insert s v).
Proof. intros inp WS HS LB s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma SCFGgG_set_ml : forall inp WS HS LB s v, SCFGgG inp WS HS LB s -> SCFGgG inp WS HS LB (set_match_length s v).
Proof. intros inp WS HS LB s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma hu_fill_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> (ds_lookahead X = 0 -> fw_wf WS HS X) ->
  SCFGgG inp WS HS LB (fst (hu_fill X flush)) /\ OUT (fst (hu_fill X flush)) = OUT X.
Proof.
  intros inp WS HS LB X flush C FW. unfold hu_fill.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGgG_fill inp WS HS LB X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; split; assumption.
Qed.

Lemma hbody_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> huff_trip_ok WS HS X flush ->
  SCFGgG inp WS HS LB (fst (deflate_huff_body X flush)) /\ (OUT X <= OUT (fst (deflate_huff_body X flush)))%nat.
Proof.
  intros inp WS HS LB X flush C (_ & FW & _ & HOK). destruct (hu_fill_framegG inp WS HS LB X flush C FW) as [C1 O1]. rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (hu_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & FOK).
  pose proof (SCFGgG_set_ml inp WS HS LB X1 0 C1) as C2. pose proof (OUT_set_ml X1 0) as O2.
  pose proof (SF_st_lit (set_match_length X1 0)) as E7.
  set (X7 := fst (st_lit (set_match_length X1 0))) in *. clearbody X7.
  pose proof (SCFGgG_SF _ _ _ _ _ _ E7 C2) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (st_lit (set_match_length X1 0))).
  - split; [apply SCFGgG_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O2, <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7, O2; apply le_n].
Qed.

Lemma OUT_hresG : forall inp WS HS LB flush f X, SCFGgG inp WS HS LB X -> huff_loop_ok WS HS f X flush ->
  (OUT X <= OUT (fst (huff_res flush f X)))%nat.
Proof.
  intros inp WS HS LB flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite huff_res_S.
  destruct (hbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  destruct (snd (deflate_huff_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
