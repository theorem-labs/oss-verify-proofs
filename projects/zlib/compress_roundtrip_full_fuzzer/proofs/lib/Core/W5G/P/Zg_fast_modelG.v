(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_fast_modelG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_fast_model.v md5                                  (base W5P/P/Zg_fast_model.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_fast_modelG — W5P/P/Zg_fast_model's size-pinned facts at every deflateInit2 geometry (mmap-port,
                ; geometry pin, kit for the deflate_fast family; beside W5P/P/Zg_fast_model, which is unchanged)

    [fbody_framegG], [ftail_safeG] / [ftail_safe_SG], [fast_safe_openG], [SCFGgG_tail_st], [OUT_fresG] over
    [SCFGgG] and the model predicates at [WS HS]; [ILIFG] / [ILIF_stepG] with the masks at [HS - 1] / [WS - 1] and the
    window / head ranges at [2 * WS] / [HS].  Everything else of Zg_fast_model carries no geometry and is used as it
    is.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5P/P/Zg_fast_model.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_fast_model.v md5                                  (base W5P/P/Zg_fast_model.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* w5-carry r2 (unit-d): P/Zg_fast_model.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fbody_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> trip_ok WS HS X flush ->
  SCFGgG inp WS HS LB (fst (st_body X flush)) /\ (OUT X <= OUT (fst (st_body X flush)))%nat.
Proof.
  intros inp WS HS LB X flush C (_ & FW & _ & HOK). destruct (fill_framegG inp WS HS LB X flush C FW) as [C1 O1]. rewrite st_body_eq2.
  destruct (snd (st_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (st_fill X flush)) in *. clearbody X1.
  destruct HOK as (_ & _ & _ & TOK). unfold st_rest.
  set (X3 := st_match (fst (st_hash X1)) (snd (st_hash X1))) in *.
  assert (E3 : SF X3 = SF X1) by (unfold X3; rewrite SF_st_match; apply SF_st_hash). clearbody X3.
  destruct TOK as (_ & _ & _ & _ & FOK).
  pose proof (SF_st_tally X3) as E7. set (X7 := fst (st_tally X3)) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E3).
  pose proof (SCFGgG_SF _ _ _ _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (st_tally X3)).
  - split; [apply SCFGgG_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Definition ftail_safeG (WS flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_fast_loop f X flush) with Some _ => True | None => tail_ok WS (fst (deflate_fast_loop f X flush)) flush end.

Lemma ftail_safe_G : forall flush f X, ftail_safe flush f X <-> ftail_safeG 32768 flush f X.
Proof. reflexivity. Qed.

Lemma ftail_safe_SG : forall WS flush f X,
  ftail_safeG WS flush (S f) X = match snd (st_body X flush) with
                                 | LCont => ftail_safeG WS flush f (fst (st_body X flush))
                                 | LBreak => tail_ok WS (fst (st_body X flush)) flush
                                 | LRet bs => True
                                 end.
Proof. intros WS flush f X. unfold ftail_safeG. rewrite floop_step'. destruct (snd (st_body X flush)); reflexivity. Qed.

Lemma fast_safe_openG : forall WS HS d flush, fast_safe d flush -> ds_w_size d = WS -> ds_hash_size d = HS ->
  DWF d /\ loop_ok WS HS (lz_fuel d) d flush /\ ftail_safeG WS flush (lz_fuel d) d.
Proof. intros WS HS d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

Lemma SCFGgG_tail_st : forall inp WS HS LB s, SCFGgG inp WS HS LB s -> SCFGgG inp WS HS LB (tail_st s).
Proof. intros inp WS HS LB s [H1 H2 H3 H9 H6 H7 H8]. constructor; assumption. Qed.  (* mmap-port fb14: SCFGgG has no g_nraw *)

Lemma OUT_fresG : forall inp WS HS LB flush f X, SCFGgG inp WS HS LB X -> loop_ok WS HS f X flush ->
  (OUT X <= OUT (fst (fast_res flush f X)))%nat.
Proof.
  intros inp WS HS LB flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite fast_res_S.
  destruct (fbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  destruct (snd (st_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_ftailres].
  - exact O'.
Qed.

Definition ILIFG (WS HS : Z) (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2^31 /\ ds_hash_mask X = HS - 1 /\ ds_w_mask X = WS - 1 /\ 0 <= ds_hash_shift X < 32
  /\ (forall j, 0 <= j < 2 * WS -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < HS -> 0 <= arr_get (ds_head X) j < 65536)
  /\ 1 <= HS <= 65536.

Lemma ILIF_G : forall X, ILIF X -> ILIFG 32768 32768 X.
Proof.
  intros X (H1 & H2 & H3 & H4 & H5 & H6 & H7). unfold ILIFG.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj _ (conj _ _)))))));
    [intros j Hj; apply H6; lia| intros j Hj; apply H7; lia| lia].
Qed.

Lemma ILIF_stepG : forall WS HS X, ILIFG WS HS X ->
  ILIFG WS HS (insl_st X) /\ ds_strstart (insl_st X) = ds_strstart X + 1 /\ ds_match_length (insl_st X) = ds_match_length X - 1.
Proof.
  intros WS HS X (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & HH).
  unfold ILIFG, insl_st, ins_str. cbv zeta. dsred.
  pose proof (update_hash_range (set_strstart X (ds_strstart X + 1)) (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 1 + 2)) ltac:(dsred; lia)) as Hh.
  dsred in Hh. rewrite Hhm in Hh.
  set (h := update_hash _ _ _) in *.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
  intros j Hj; rewrite arr_get_set; destruct (_ && _); [pose proof (wrap16_range (ds_strstart X + 1)); lia | apply Hhb; exact Hj].
Qed.
