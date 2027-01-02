(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallL0H — J2-M4 at level 0, L6 part 1: the frames, the entry drain, the zlib header and the trailer
      at level 0 (pc-inflate,           )

    The level-0 siblings of             's IRelCallE / IRelCallH / IRelCallF pieces:
    - S5: [em_core_b0] through last_flush / status / msg / wrap stores ([em_core_b0_same]), the drain
      ([em_core_b0_fp]), the header ([pair_zlib_header_l0]) and the trailer ([m4_trailer0]); the em_core half is
      rebuilt with [DStEm0.em_core_b0_of] from [DSt5L0.q5];
    - RT: [mt0_inv] / [fin0_inv] through stores that leave cfg, wrap, the matcher state and the input alone. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallB Core.Bridge.IRelCallD Core.Bridge.IRelCallHG
  Core.Bridge.IRelCallT Core.Bridge.IRelCallR2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallF Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader
  Core.Bridge.DEmit.DSt5L0 Core.Bridge.DEmit.DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZTrailLive
  Core.Bridge.DEmit.DGzTrailLive.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  em_core_b0: the facts, the stores, the drain                          *)
(* ------------------------------------------------------------------------- *)

Lemma q5_of_e0_g : forall s, em_core_b0_w s -> q5 s s.
Proof.
  intros s [_ [[C0 _] _] _ _]. split; [reflexivity|]. split; [exact (ecw_pbb _ C0) | exact (ecw_bib _ C0)].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma q5_of_e0 : forall s, em_core_b0 s -> q5 s s.
Proof.
  intros. first [ eapply q5_of_e0_g; via_g_close
    | apply s5_geom_of_g; eapply q5_of_e0_g; via_g_close ].
Qed.

Lemma e0_all_g : forall s, em_core_b0_w s ->
  ubsan_halts.Z.DeflateState.ds_level s = 0 /\ ubsan_halts.Z.DeflateState.ds_sym_next s = 0 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s
  /\ ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s * 4 /\ 128 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768.
Proof.
  intros s [L [[C0 _] (Q1 & Q2 & Q3 & Q4)] Sy Bv].
  split; [exact L|]. split; [exact Sy|]. split; [exact Bv|]. split; [exact Q1|]. split; [exact Q2|].
  split; [exact Q3|]. split; [exact Q4|]. split; [exact (ecw_tout _ C0)|]. split; [exact (ecw_aout _ C0)|].
  split; [exact (ecw_room _ C0)|]. split; [exact (ecw_pbl _ C0) | exact (ecw_lbs _ C0)].
Qed.
Lemma e0_all : forall s, em_core_b0 s ->
  ubsan_halts.Z.DeflateState.ds_level s = 0 /\ ubsan_halts.Z.DeflateState.ds_sym_next s = 0 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7
  /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s
  /\ ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <= arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) /\ 0 <=
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s * 4 /\ 2048 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768.
Proof.
  (* the G form's queue bound is 128 (every memory level); 2048 comes from the old record's own core *)
  intros s H.
  destruct (e0_all_g s (em_core_b0_to_w s H)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  destruct H as [_ [[C0 _] _] _ _].
  pose proof (ec_lbs _ C0) as L. change (2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768) in L.
  repeat split; first [assumption | lia].
Qed.

Lemma em_core_b0_facts_g : forall s, em_core_b0_w s ->
  flush_room s /\ fp_ok s /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s < 2 ^ 32
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 64.
Proof. intros s [_ C _ _]. exact (em_core_b_facts_g _ C). Qed.
Lemma em_core_b0_facts : forall s, em_core_b0 s ->
  flush_room s /\ fp_ok s /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s < 2 ^ 32
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 64.
Proof.
  intros. first [ eapply em_core_b0_facts_g; via_g_close
    | apply s5_geom_of_g; eapply em_core_b0_facts_g; via_g_close ].
Qed.

Lemma em_core_b0_same_g : forall s s', em_core_b0_w s ->
  tv s' = tv s -> ubsan_halts.Z.DeflateState.ds_pending_buf s' = ubsan_halts.Z.DeflateState.ds_pending_buf s ->
    ubsan_halts.Z.DeflateState.ds_bi_buf s' = ubsan_halts.Z.DeflateState.ds_bi_buf s ->
  ubsan_halts.Z.DeflateState.ds_bi_valid s' = ubsan_halts.Z.DeflateState.ds_bi_valid s ->
    ubsan_halts.Z.DeflateState.ds_pending s' = ubsan_halts.Z.DeflateState.ds_pending s ->
  ubsan_halts.Z.DeflateState.ds_pending_out s' = ubsan_halts.Z.DeflateState.ds_pending_out s ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) -> em_core_b0_w s'.
Proof.
  intros s s' He T Pb Bb Bv P Po To Ao.
  destruct (e0_all_g s He) as (_ & _ & B0 & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & _).
  apply (em_core_b0_of_g s s' He (q5_eq s s s' (q5_of_e0_g s He) T Pb Bb));
    rewrite ?Bv, ?P, ?Po, ?To, ?Ao, ?Pb; assumption.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b0_same : forall s s', em_core_b0 s ->
  tv s' = tv s -> ubsan_halts.Z.DeflateState.ds_pending_buf s' = ubsan_halts.Z.DeflateState.ds_pending_buf s ->
    ubsan_halts.Z.DeflateState.ds_bi_buf s' = ubsan_halts.Z.DeflateState.ds_bi_buf s ->
  ubsan_halts.Z.DeflateState.ds_bi_valid s' = ubsan_halts.Z.DeflateState.ds_bi_valid s ->
    ubsan_halts.Z.DeflateState.ds_pending s' = ubsan_halts.Z.DeflateState.ds_pending s ->
  ubsan_halts.Z.DeflateState.ds_pending_out s' = ubsan_halts.Z.DeflateState.ds_pending_out s ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') =
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) -> em_core_b0 s'.
Proof.
  intros s s' He T Pb Bb Bv P Po To Ao.
  assert (Lb : ubsan_halts.Z.DeflateState.ds_lit_bufsize s' = ubsan_halts.Z.DeflateState.ds_lit_bufsize s) by (unfold tv
    in T; congruence).
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L).
  apply em_core_b0_of_w; [lia|].
  exact (em_core_b0_same_g s s' (em_core_b0_to_w s He) T Pb Bb Bv P Po To Ao).
Qed.

Ltac e0_same_g He := apply (em_core_b0_same_g _ _ He); reflexivity.

Ltac e0_same He := apply (em_core_b0_same _ _ He); reflexivity.

Lemma e0_set_last_flush_g : forall s v, em_core_b0_w s -> em_core_b0_w (ubsan_halts.Z.DeflateState.set_last_flush s v).
Proof. intros s v He. e0_same_g He. Qed.
(* Corollary of the general lemma above. *)
Lemma e0_set_last_flush : forall s v, em_core_b0 s -> em_core_b0 (ubsan_halts.Z.DeflateState.set_last_flush s v).
Proof.
  intros s v He. apply em_core_b0_of_w; [|exact (e0_set_last_flush_g s v (em_core_b0_to_w s He))].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact (proj1 L).
Qed.
Lemma e0_set_status_g : forall s v, em_core_b0_w s -> em_core_b0_w (ubsan_halts.Z.DeflateState.set_status s v).
Proof. intros s v He. e0_same_g He. Qed.
(* Corollary of the general lemma above. *)
Lemma e0_set_status : forall s v, em_core_b0 s -> em_core_b0 (ubsan_halts.Z.DeflateState.set_status s v).
Proof.
  intros s v He. apply em_core_b0_of_w; [|exact (e0_set_status_g s v (em_core_b0_to_w s He))].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact (proj1 L).
Qed.
Lemma e0_set_wrap_g : forall s v, em_core_b0_w s -> em_core_b0_w (ubsan_halts.Z.DeflateState.set_wrap s v).
Proof. intros s v He. e0_same_g He. Qed.
(* Corollary of the general lemma above. *)
Lemma e0_set_wrap : forall s v, em_core_b0 s -> em_core_b0 (ubsan_halts.Z.DeflateState.set_wrap s v).
Proof.
  intros s v He. apply em_core_b0_of_w; [|exact (e0_set_wrap_g s v (em_core_b0_to_w s He))].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact (proj1 L).
Qed.
Lemma e0_msg_g : forall s m, em_core_b0_w s -> em_core_b0_w (ubsan_halts.Z.DeflateState.set_strm s
  (ubsan_halts.Z.DeflateState.cset_msg (ubsan_halts.Z.DeflateState.ds_strm s) m)).
Proof. intros s m He. e0_same_g He. Qed.
(* Corollary of the general lemma above. *)
Lemma e0_msg : forall s m, em_core_b0 s -> em_core_b0 (ubsan_halts.Z.DeflateState.set_strm s
  (ubsan_halts.Z.DeflateState.cset_msg (ubsan_halts.Z.DeflateState.ds_strm s) m)).
Proof.
  intros s m He. apply em_core_b0_of_w; [|exact (e0_msg_g s m (em_core_b0_to_w s He))].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact (proj1 L).
Qed.

Lemma em_core_b0_fp_g : forall s, em_core_b0_w s -> em_core_b0_w (ubsan_halts.Z.DeflateLz.flush_pending s).
Proof.
  intros s He. destruct (e0_all_g s He) as (_ & _ & B0 & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  destruct (fp_facts7 s ltac:(lia) Q1 ltac:(lia) Q4 ltac:(lia) K1 ltac:(lia))
    as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10).
  apply (em_core_b0_of_g s _ He (q5_fp _ _ (q5_of_e0_g s He))).
  - rewrite P2. exact B0.
  - exact P4.
  - exact P5.
  - rewrite P1. lia.
  - exact P10.
  - lia.
  - lia.
  - rewrite P1. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b0_fp : forall s, em_core_b0 s -> em_core_b0 (ubsan_halts.Z.DeflateLz.flush_pending s).
Proof.
  intros s He.
  destruct (q5_fp _ _ (q5_of_e0 s He)) as (T & _).
  assert (Lb : ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateLz.flush_pending s) =
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s) by (unfold tv in T; congruence).
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L).
  apply em_core_b0_of_w; [lia|]. exact (em_core_b0_fp_g s (em_core_b0_to_w s He)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  mt0_inv / fin0_inv through stores                                     *)
(* ------------------------------------------------------------------------- *)

Lemma mt0_inv_frame_g : forall gw gm t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_ls t' =
    RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) -> RtDeflate14.zs_done
    (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t) ->
  (* B4: the symbol count, which mt_inv_g's block field reads *)
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) ->
  mt0_inv_g gw gm t -> mt0_inv_g gw gm t'.
Proof.
  intros gw gm t t' Hc Hw Hl Hi Hd Ht Hm Hs [L A I C B N Ma Ml Pl]. constructor.
  - rewrite Hc. exact L.
  - rewrite Hl. exact A.
  - apply ((mt_inv_g_frame gw gm) (rt_idle t)); unfold rt_idle;
      cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.d_strm
        RtDeflate14.setD_ls];
      rewrite ?Hc, ?Hw, ?Hl, ?Hi, ?Hd, ?Ht, ?Hs; first [reflexivity | exact I].
  - unfold chain_m in *. rewrite Hc, Hl, Hm. exact C.
  - rewrite Hl. exact B.
  - rewrite Hc, Hl. exact N.
  - rewrite Hl. exact Ma.
  - rewrite Hl. exact Ml.
  - rewrite Hl. exact Pl.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt0_inv_frame : forall t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_ls t' =
    RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) -> RtDeflate14.zs_done
    (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t) ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) -> mt0_inv t ->
    mt0_inv t'.
Proof.
  intros t t' Hc Hw Hl Hi Hd Ht Hm Hs H.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  apply (mt0_inv_of_g _ (mt0_inv_frame_g 15 8 t t' Hc Hw Hl Hi Hd Ht Hm Hs (mt0_inv_to_g t H))).
  rewrite Hw. lia.
Qed.

Lemma fin0_inv_frame_g : forall gw gm t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_status t'
    = RtDeflate14.d_status t ->
  RtDeflate14.d_ls t' = RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) -> RtDeflate14.zs_done
    (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t) ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) ->   (* B4: as
    mt0_inv_frame_g *)
  fin0_inv_g gw gm t -> fin0_inv_g gw gm t'.
Proof.
  intros gw gm t t' Hc Hw Hs Hl Hi Hd Ht Hm Hy (W & S & L & M).
  split; [rewrite Hw; exact W|]. split; [rewrite Hs; exact S|]. split; [rewrite Hl; exact L|].
  apply ((mt0_inv_frame_g gw gm) (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t)); cbn [RtDeflate14.d_cfg
    RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_ts RtDeflate14.setD_wrap];
    first [assumption | reflexivity | rewrite Hw; reflexivity].
Qed.
(* Corollary of the general lemma above. *)
Lemma fin0_inv_frame : forall t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_status t'
    = RtDeflate14.d_status t ->
  RtDeflate14.d_ls t' = RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) -> RtDeflate14.zs_done
    (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t) ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) -> fin0_inv t ->
    fin0_inv t'.
Proof.
  intros t t' Hc Hw Hs Hl Hi Hd Ht Hm Hy H.
  assert (G : fin0_inv_g 15 8 t).
  { destruct H as (W & S & L & M). split; [unfold fin_wrap; lia|]. split; [exact S|]. split; [exact L|].
    exact (mt0_inv_to_g _ M). }
  destruct H as (W & _).
  destruct (fin0_inv_frame_g 15 8 t t' Hc Hw Hs Hl Hi Hd Ht Hm Hy G) as (_ & S & L & M).
  split; [rewrite Hw; exact W|]. split; [exact S|]. split; [exact L|].
  apply (mt0_inv_of_g _ M).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t') t')) with (- RtDeflate14.d_wrap t').
    rewrite Hw. lia.
Qed.

Lemma mt0_set_lastflush_g : forall gw gm t v, mt0_inv_g gw gm t -> mt0_inv_g gw gm (RtDeflate14.setD_lastflush v t).
Proof. intros gw gm t v H. apply ((mt0_inv_frame_g gw gm) t); first [reflexivity | exact H]. Qed.
(* Corollary of the general lemma above. *)
Lemma mt0_set_lastflush : forall t v, mt0_inv t -> mt0_inv (RtDeflate14.setD_lastflush v t).
Proof.
  intros t v H.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  apply (mt0_inv_of_g _ (mt0_set_lastflush_g 15 8 t v (mt0_inv_to_g t H))).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_lastflush v t)) with (RtDeflate14.d_wrap t). lia.
Qed.

Lemma mt0_set_status_g : forall gw gm t v, mt0_inv_g gw gm t -> mt0_inv_g gw gm (RtDeflate14.setD_status v t).
Proof. intros gw gm t v H. apply ((mt0_inv_frame_g gw gm) t); first [reflexivity | exact H]. Qed.
(* Corollary of the general lemma above. *)
Lemma mt0_set_status : forall t v, mt0_inv t -> mt0_inv (RtDeflate14.setD_status v t).
Proof.
  intros t v H.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  apply (mt0_inv_of_g _ (mt0_set_status_g 15 8 t v (mt0_inv_to_g t H))).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_status v t)) with (RtDeflate14.d_wrap t). lia.
Qed.

Lemma fin0_set_lastflush_g : forall gw gm t v, fin0_inv_g gw gm t -> fin0_inv_g gw gm (RtDeflate14.setD_lastflush v t).
Proof. intros gw gm t v H. apply ((fin0_inv_frame_g gw gm) t); first [reflexivity | exact H]. Qed.
(* Corollary of the general lemma above. *)
Lemma fin0_set_lastflush : forall t v, fin0_inv t -> fin0_inv (RtDeflate14.setD_lastflush v t).
Proof.
  intros t v H.
  assert (G : fin0_inv_g 15 8 t).
  { destruct H as (Hw & Hs & Hl & Hm). split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|].
    exact (mt0_inv_to_g _ Hm). }
  destruct H as (W & _).
  destruct (fin0_set_lastflush_g 15 8 t v G) as (_ & S & La & M).
  split; [exact W|]. split; [exact S|]. split; [exact La|].
  apply (mt0_inv_of_g _ M).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap (RtDeflate14.setD_lastflush v t))
    (RtDeflate14.setD_lastflush v t)))
    with (- RtDeflate14.d_wrap t). lia.
Qed.

Lemma mt0_fp_g : forall gw gm t, mt0_inv_g gw gm t -> mt0_inv_g gw gm (RtDeflate14.flush_pending t).
Proof.
  intros gw gm t H.
  destruct (rt_flush_pending_frame t) as (F1 & _ & _ & F4 & F5 & F6 & F7 & F8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & F22).
  exact ((mt0_inv_frame_g gw gm) t _ F1 F4 F5 F6 F7 F8 F22 (flush_pending_symnext t) H).
Qed.
(* Corollary of the general lemma above. *)
Lemma mt0_fp : forall t, mt0_inv t -> mt0_inv (RtDeflate14.flush_pending t).
Proof.
  intros t H.
  destruct (rt_flush_pending_frame t) as (_ & _ & _ & F4 & _).
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  apply (mt0_inv_of_g _ (mt0_fp_g 15 8 t (mt0_inv_to_g t H))). rewrite F4. lia.
Qed.

Lemma fin0_fp_g : forall gw gm t, fin0_inv_g gw gm t -> fin0_inv_g gw gm (RtDeflate14.flush_pending t).
Proof.
  intros gw gm t H.
  destruct (rt_flush_pending_frame t) as (F1 & F2 & _ & F4 & F5 & F6 & F7 & F8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & F22).
  exact ((fin0_inv_frame_g gw gm) t _ F1 F4 F2 F5 F6 F7 F8 F22 (flush_pending_symnext t) H).
Qed.
(* Corollary of the general lemma above. *)
Lemma fin0_fp : forall t, fin0_inv t -> fin0_inv (RtDeflate14.flush_pending t).
Proof.
  intros t H.
  destruct (rt_flush_pending_frame t) as (_ & _ & _ & F4 & _).
  assert (G : fin0_inv_g 15 8 t).
  { destruct H as (Hw & Hs & Hl & Hm). split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|].
    exact (mt0_inv_to_g _ Hm). }
  destruct H as (W & _).
  destruct (fin0_fp_g 15 8 t G) as (_ & S & La & M).
  split; [rewrite F4; exact W|]. split; [exact S|]. split; [exact La|].
  apply (mt0_inv_of_g _ M).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap (RtDeflate14.flush_pending t))
    (RtDeflate14.flush_pending t)))
    with (- RtDeflate14.d_wrap (RtDeflate14.flush_pending t)).
  rewrite F4. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The zlib header at level 0                                            *)
(* ------------------------------------------------------------------------- *)

Lemma q5_put_byte : forall s0 s c, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.put_byte s c).
Proof.
  intros s0 s c (T & P & B). split; [|split; [exact (pbb_put_byte s c P) | rewrite bib_put_byte; exact B]].
  rewrite <- T. unfold tv, ubsan_halts.Z.DeflateState.put_byte. cbv zeta. s5bw. rewrite arr_len_set. reflexivity.
Qed.

Lemma q5_psm : forall s0 s b, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateLz.putShortMSB s b).
Proof. intros s0 s b H. rewrite s5_putShortMSB_eq. apply q5_put_byte, q5_put_byte, H. Qed.

Lemma q5_set_strm : forall s0 s st, q5 s0 s -> ubsan_halts.Z.DeflateState.cs_data_type st =
  ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  q5 s0 (ubsan_halts.Z.DeflateState.set_strm s st).
Proof.
  intros s0 s st (T & P & B) E. split; [rewrite <- T; unfold tv; autorewrite with s5f_strm; rewrite E; reflexivity|].
  split; [exact P | exact B].
Qed.

Lemma q5_set_status : forall s0 s v, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateState.set_status s v).
Proof. intros s0 s v H. q5_frame H. Qed.

Lemma q5_zhdr : forall s0 s, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateSafe.zhdr_st s).
Proof.
  intros s0 s H. unfold ubsan_halts.Z.DeflateSafe.zhdr_st.
  apply q5_set_status. apply q5_set_strm; [|reflexivity].
  apply q5_if; [apply q5_psm, q5_psm|]; apply q5_psm, H.
Qed.

Lemma biv_put_byte : forall s c, ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_bi_valid s.
Proof. intros s c. reflexivity. Qed.

(** One byte into the queue: the queue grows by one, nothing else the level-0 core reads moves. *)
Lemma pb_facts : forall s c,
  ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte s c) =
    ubsan_halts.Z.DeflateState.ds_pending s + 1
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateState.put_byte s c) =
    ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.put_byte s c) = ubsan_halts.Z.DeflateState.ds_strm s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateState.put_byte s c)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s)
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateState.put_byte s c) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s.
Proof.
  intros s c. unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta.
  autorewrite with s5f_pending s5f_pending_buf. rewrite arr_len_set. repeat split; reflexivity.
Qed.

Lemma psm_more : forall s b,
  ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateLz.putShortMSB s b) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateLz.putShortMSB
    s b) = ubsan_halts.Z.DeflateState.ds_strm s.
Proof.
  intros s b. rewrite s5_putShortMSB_eq. rewrite !biv_put_byte. split; [reflexivity|].
  destruct (putShortMSB_strstart_strm s b) as (_ & E). rewrite s5_putShortMSB_eq in E. exact E.
Qed.

Lemma zhdr_facts : forall s,
  ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateSafe.zhdr_st s) =
    ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_pending s + 2 <= ubsan_halts.Z.DeflateState.ds_pending
    (ubsan_halts.Z.DeflateSafe.zhdr_st s) <= ubsan_halts.Z.DeflateState.ds_pending s + 6
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateSafe.zhdr_st s) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateSafe.zhdr_st s))
    = ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateSafe.zhdr_st s))
    = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateSafe.zhdr_st s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s. unfold ubsan_halts.Z.DeflateSafe.zhdr_st. cbv zeta.
  match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?h] => set (h0 := h); clearbody h0 end.
  destruct (psm_facts s h0) as (A1 & A2 & A3 & A4 & A5). destruct (psm_more s h0) as (A6 & A7).
  rewrite A5.
  cbn [ubsan_halts.Z.DeflateState.ds_pending ubsan_halts.Z.DeflateState.ds_pending_out
    ubsan_halts.Z.DeflateState.ds_bi_valid ubsan_halts.Z.DeflateState.ds_pending_buf ubsan_halts.Z.DeflateState.ds_strm
    ubsan_halts.Z.DeflateState.set_status ubsan_halts.Z.DeflateState.set_strm
       ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cs_avail_out
         ubsan_halts.Z.DeflateState.cset_adler].
  destruct (negb (ubsan_halts.Z.DeflateState.ds_strstart s =? 0)).
  - match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB
    (ubsan_halts.Z.DeflateLz.putShortMSB s h0) ?b1) ?b2] =>
      destruct (psm_facts (ubsan_halts.Z.DeflateLz.putShortMSB s h0) b1) as (B1 & B2 & B3 & B4 & _);
      destruct (psm_more (ubsan_halts.Z.DeflateLz.putShortMSB s h0) b1) as (B6 & B7);
      destruct (psm_facts (ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s h0) b1) b2) as (C1
        & C2 & C3 & C4 & _);
      destruct (psm_more (ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s h0) b1) b2) as (C6
        & C7) end.
    rewrite C2, B2, A2, C3, B3, A3, C6, B6, A6, C4, B4, A4, C7, B7, A7. repeat split; lia.
  - rewrite A2, A3, A6, A4, A7. repeat split; lia.
Qed.

Theorem pair_zlib_header_l0_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.zlib_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_zlib_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)).
Proof.
  intros s t pre_out pre_in Hrel He Hp. cbv zeta.
  destruct (e0_all_g s He) as (L0 & Sy0 & B0 & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  pose proof (Q4 Hp) as Hpo.
  destruct (em_core_b0_facts_g s He) as (_ & Hok & _).
  destruct (pair_zhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) ltac:(lia) Hok)
    as (H1 & Hr1 & Hok1).
  destruct (zhdr_facts s) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6).
  assert (B1 : em_core_b0_w (ubsan_halts.Z.DeflateSafe.zhdr_st s)).
  { apply (em_core_b0_of_g s _ He (q5_zhdr s s (q5_of_e0_g s He))); rewrite ?Z1, ?Z3, ?Z4, ?Z5, ?Z6; try lia. }
  destruct (em_core_b0_facts_g _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b0_fp_g _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_zlib_header_eq. cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.zhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (e0_set_last_flush_g _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.
(* Corollary of the general lemma above. *)
Theorem pair_zlib_header_l0 : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.zlib_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_zlib_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)).
Proof.
  intros s t pre_out pre_in Hrel He Hp. cbv zeta.
  pose proof (pair_zlib_header_l0_g s t pre_out pre_in Hrel (em_core_b0_to_w s He) Hp) as G.
  cbv zeta in G. destruct G as (D & Ec & B).
  split; [exact D|]. split; [exact Ec|].
  apply em_core_b0_of_w; [|exact B].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L).
  destruct Hrel as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G0 & _) & _).
  destruct D as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & _) & _).
  assert (C2 : RtDeflate14.d_cfg (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) = RtDeflate14.d_cfg t)
    by (rewrite RtParamsFacts.cf_flush_pending; reflexivity).
  assert (C3 : forall b : bool, RtDeflate14.d_cfg (if b then RtDeflate14.setD_lastflush (-1) (RtDeflate14.flush_pending
    (RtDeflate14.zlib_header t))
                                  else RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) = RtDeflate14.d_cfg t)
    by (intros []; exact C2).
  rewrite C3 in G1. lia.
Qed.

(** The gzip header at level 0 (statement r3, GZIP_STATE; the gzhead = Z_NULL arm, the only one either model has):
                's [IRelCallHG.pair_gzhdr_st_g] for the relation, q5 for em_core_b0. *)
Lemma q5_gzhdr : forall s0 s, q5 s0 s -> q5 s0 (ubsan_halts.Z.DeflateSafe.gzhdr_st s).
Proof.
  intros s0 s H. unfold ubsan_halts.Z.DeflateSafe.gzhdr_st.
  cbv zeta.
  apply q5_set_status.
  do 10 apply q5_put_byte.
  apply q5_set_strm; [exact H | reflexivity].
Qed.

Lemma pb_pending : forall s c, ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_pending s + 1.
Proof. intros s c. exact (proj1 (pb_facts s c)). Qed.
Lemma pb_pending_out : forall s c, ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_pending_out s.
Proof. intros s c. exact (proj1 (proj2 (pb_facts s c))). Qed.
Lemma pb_strm : forall s c, ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.put_byte s c) =
  ubsan_halts.Z.DeflateState.ds_strm s.
Proof. intros s c. exact (proj1 (proj2 (proj2 (pb_facts s c)))). Qed.
Lemma pb_plen : forall s c, arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateState.put_byte s
  c)) = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof. intros s c. exact (proj1 (proj2 (proj2 (proj2 (pb_facts s c))))). Qed.

Lemma gzhdr_facts : forall s,
  ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.DeflateSafe.gzhdr_st s) =
    ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateSafe.gzhdr_st s) =
    ubsan_halts.Z.DeflateState.ds_pending s + 10
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.DeflateSafe.gzhdr_st s) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateSafe.gzhdr_st s))
    = ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateSafe.gzhdr_st s))
    = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s. unfold ubsan_halts.Z.DeflateSafe.gzhdr_st.
  cbv zeta.
  (* rewrites only: a cbn here left the kernel a conversion of the whole byte chain (Qed > 60 s, g6) *)
  autorewrite with s5f_status.
  rewrite !pb_pending, !pb_pending_out, !pb_strm, !pb_plen, !biv_put_byte.
  autorewrite with s5f_strm s5c_adler.
  (repeat split; lia).
Qed.

Theorem pair_gzip_header_l0_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.gzip_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)).
Proof.
  intros s t pre_out pre_in Hrel He Hp. cbv zeta.
  destruct (e0_all_g s He) as (L0 & Sy0 & B0 & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  pose proof (Q4 Hp) as Hpo.
  destruct (em_core_b0_facts_g s He) as (_ & Hok & _).
  destruct (IRelCallHG.pair_gzhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia])
    ltac:(lia) Hok) as (H1 & Hr1 & Hok1).
  destruct (gzhdr_facts s) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6).
  assert (B1 : em_core_b0_w (ubsan_halts.Z.DeflateSafe.gzhdr_st s)).
  { apply (em_core_b0_of_g s _ He (q5_gzhdr s s (q5_of_e0_g s He))).
    all: (rewrite ?Z1, ?Z2, ?Z3, ?Z4, ?Z5, ?Z6; lia). }
  destruct (em_core_b0_facts_g _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b0_fp_g _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_gzip_header_eq.
  cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.gzhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (e0_set_last_flush_g _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.
(* Corollary of the general lemma above. *)
Theorem pair_gzip_header_l0 : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.gzip_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_gzip_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_gzip_header s)).
Proof.
  intros s t pre_out pre_in Hrel He Hp. cbv zeta.
  pose proof (pair_gzip_header_l0_g s t pre_out pre_in Hrel (em_core_b0_to_w s He) Hp) as G.
  cbv zeta in G. destruct G as (D & Ec & B).
  split; [exact D|]. split; [exact Ec|].
  apply em_core_b0_of_w; [|exact B].
  destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L).
  destruct Hrel as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G0 & _) & _).
  destruct D as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & _) & _).
  assert (C2 : RtDeflate14.d_cfg (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) = RtDeflate14.d_cfg t)
    by (rewrite RtParamsFacts.cf_flush_pending; reflexivity).
  assert (C3 : forall b : bool, RtDeflate14.d_cfg (if b then RtDeflate14.setD_lastflush (-1) (RtDeflate14.flush_pending
    (RtDeflate14.gzip_header t))
                                  else RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) = RtDeflate14.d_cfg t)
    by (intros []; exact C2).
  rewrite C3 in G1. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The trailer at level 0                                                *)
(* ------------------------------------------------------------------------- *)

Theorem m4_trailer0_g : forall gw gm s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv_g gw gm t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  RtDeflate14.d_status t = RtDeflate14.FINISH_STATE -> RtDeflate14.d_wrap t <> 0 ->
  exists code t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_trailer s) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in
    /\ fin0_inv_g gw gm t' /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_trailer s)).
Proof.
  intros gw gm s t pre_out pre_in Hrel Hm0 He Hp Hfin Hnr.
  destruct (e0_all_g s He) as (L0 & Sy0 & B0 & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  pose proof (Q4 Hp) as Hpo.
  destruct (em_core_b0_facts_g s He) as (_ & Hok & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & _ & Hwrap & _).
  pose proof ((m0g_idle _ _) _ Hm0) as I. pose proof ((mtg_wrap _ _) _ I) as Hw1.
  change (0 <= RtDeflate14.d_wrap t <= 2) in Hw1.
  assert (Hw1x : RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2) by lia. clear Hw1. rename Hw1x into Hw1.
  assert (Hw0w : ubsan_halts.Z.DeflateState.ds_wrap s = 1 \/ ubsan_halts.Z.DeflateState.ds_wrap s = 2) by (rewrite
    Hwrap; exact Hw1).
  destruct (DGzTrailLive.pair_deflate_trailer_live_w s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) Hok
              Hw0w ltac:(lia) ltac:(lia)) as (t' & Eq & Hrel').
  exists (snd (ubsan_halts.Z.Deflate.deflate_trailer s)), t'. split; [exact Eq|]. split; [reflexivity|]. split; [exact
    Hrel'|].
  split.
  - unfold RtDeflate14.deflate_trailer in Eq. cbv zeta in Eq.
    match type of Eq with context [RtDeflate14.flush_pending ?y] => set (y1 := y) in Eq end.
    destruct (rt_flush_pending_frame y1) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _ & _ & _ & _ & _ & _ & _ & _ & _
                                             & _ & _ & _ & _ & R22).
    assert (W : RtDeflate14.d_wrap (RtDeflate14.flush_pending y1) = RtDeflate14.d_wrap t) by (rewrite R4; reflexivity).
    replace (Z.ltb 0 (RtDeflate14.d_wrap (RtDeflate14.flush_pending y1))) with true in Eq
      by (rewrite W; destruct Hw1 as [E|E]; rewrite E; reflexivity).
    cbv iota in Eq.
    injection Eq as _ Et. subst t'.
    split; [cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]; rewrite W; destruct Hw1 as [E|E]; rewrite E; [left | right;
      left]; reflexivity|].
    split; [exact (eq_trans R2 Hfin)|]. split.
    + change (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.flush_pending y1)) = 0). rewrite R5. exact
      ((m0g_la _ _) _ Hm0).
    + apply ((mt0_inv_frame_g gw gm) t); cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm
      RtDeflate14.d_ts RtDeflate14.setD_wrap];
        first [exact R1 | exact R5 | exact R6 | exact R7 | exact R8 | exact Hm0 | idtac].
      * rewrite W. lia.
      * rewrite R22. unfold y1. cbn [RtDeflate14.d_ts RtDeflate14.setD_ts]. destruct (RtDeflate14.d_wrap t =? 2);
        reflexivity.
      * (* B4: the trailer moves bits only; the symbol count stays *)
        rewrite flush_pending_symnext. unfold y1. cbn [RtDeflate14.d_ts RtDeflate14.setD_ts]. destruct
          (RtDeflate14.d_wrap t =? 2); reflexivity.
  - unfold ubsan_halts.Z.Deflate.deflate_trailer. cbv zeta.
    destruct Hw0w as [Hw0 | Hw0]; rewrite Hw0.
    2: { (* gzip: eight put_bytes (CRC-32 and ISIZE, LSB first), each through q5 *)
      change (Z.eqb 2 2) with true. cbv iota.
      pose proof (q5_of_e0_g s He) as QA0.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte s ?c] =>
        pose proof (q5_put_byte s s c QA0) as QA1; destruct (pb_facts s c) as (P1 & O1 & S1 & L1 & V1);
        set (u1 := ubsan_halts.Z.DeflateState.put_byte s c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u1 ?c] =>
        pose proof (q5_put_byte s u1 c QA1) as QA2; destruct (pb_facts u1 c) as (P2 & O2 & S2 & L2 & V2);
        set (u2 := ubsan_halts.Z.DeflateState.put_byte u1 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u2 ?c] =>
        pose proof (q5_put_byte s u2 c QA2) as QA3; destruct (pb_facts u2 c) as (P3 & O3 & S3 & L3 & V3);
        set (u3 := ubsan_halts.Z.DeflateState.put_byte u2 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u3 ?c] =>
        pose proof (q5_put_byte s u3 c QA3) as QA4; destruct (pb_facts u3 c) as (P4 & O4 & S4 & L4 & V4);
        set (u4 := ubsan_halts.Z.DeflateState.put_byte u3 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u4 ?c] =>
        pose proof (q5_put_byte s u4 c QA4) as QA5; destruct (pb_facts u4 c) as (P5 & O5 & S5 & L5 & V5);
        set (u5 := ubsan_halts.Z.DeflateState.put_byte u4 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u5 ?c] =>
        pose proof (q5_put_byte s u5 c QA5) as QA6; destruct (pb_facts u5 c) as (P6 & O6 & S6 & L6 & V6);
        set (u6 := ubsan_halts.Z.DeflateState.put_byte u5 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u6 ?c] =>
        pose proof (q5_put_byte s u6 c QA6) as QA7; destruct (pb_facts u6 c) as (P7 & O7 & S7 & L7 & V7);
        set (u7 := ubsan_halts.Z.DeflateState.put_byte u6 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u7 ?c] =>
        pose proof (q5_put_byte s u7 c QA7) as QA8; destruct (pb_facts u7 c) as (P8 & O8 & S8 & L8 & V8);
        set (u8 := ubsan_halts.Z.DeflateState.put_byte u7 c) in * end.
      assert (B8 : em_core_b0_w u8).
      { apply (em_core_b0_of_g s u8 He QA8); rewrite ?S8, ?S7, ?S6, ?S5, ?S4, ?S3, ?S2, ?S1; lia. }
      pose proof (em_core_b0_fp_g u8 B8) as B9.
      cbn [fst].
      destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_wrap (ubsan_halts.Z.DeflateLz.flush_pending u8))); [apply
        e0_set_wrap_g|]; exact B9. }
    change (Z.eqb 1 2) with false. cbv iota.
    match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?b] =>
      destruct (psm_facts s b) as (A1 & A2 & A3 & A4 & _); destruct (psm_more s b) as (A6 & A7);
      pose proof (q5_psm s s b (q5_of_e0_g s He)) as QA;
      set (s1 := ubsan_halts.Z.DeflateLz.putShortMSB s b) in * end.
    match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s1 ?b] =>
      destruct (psm_facts s1 b) as (C1 & C2 & C3 & C4 & _); destruct (psm_more s1 b) as (C6 & C7);
      pose proof (q5_psm s s1 b QA) as QC;
      set (s2 := ubsan_halts.Z.DeflateLz.putShortMSB s1 b) in * end.
    assert (B2 : em_core_b0_w s2).
    { apply (em_core_b0_of_g s s2 He QC); rewrite ?C6, ?A6, ?C2, ?A2, ?C3, ?A3, ?C4, ?A4, ?C7, ?A7; try lia. }
    pose proof (em_core_b0_fp_g s2 B2) as B3.
    cbn [fst].
    destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_wrap (ubsan_halts.Z.DeflateLz.flush_pending s2))); [apply
      e0_set_wrap_g|]; exact B3.
Qed.
(* Corollary of the general lemma above. *)
Theorem m4_trailer0 : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt0_inv t -> em_core_b0 s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  RtDeflate14.d_status t = RtDeflate14.FINISH_STATE ->
  exists code t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_trailer s) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in
    /\ fin0_inv t' /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_trailer s)).
Proof.
  intros s t pre_out pre_in Hrel Hm0 He Hp Hfin.
  pose proof (m0_idle _ Hm0) as I.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) I)) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  pose proof (k3_wrap_g _ _ _ (mt_inv_to_g _ I)) as Wc.
  change (Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t) in Wc.
  destruct (m4_trailer0_g 15 8 s t pre_out pre_in Hrel (mt0_inv_to_g t Hm0) (em_core_b0_to_w s He) Hp Hfin
              ltac:(lia)) as (code & t' & E & Ec & D & F & B).
  pose proof (RtParamsFacts.cf_trailer _ _ _ E) as Ecf.
  destruct F as (Fw & S & La & M).
  pose proof (k3_wrap_g _ _ _ (m0g_idle _ _ _ M)) as Wc'.
  change (Chunk.dg_wrap (RtDeflate14.d_cfg t') = - RtDeflate14.d_wrap t') in Wc'.
  rewrite Ecf, Wc in Wc'.
  exists code, t'. split; [exact E|]. split; [exact Ec|]. split; [exact D|].
  split.
  - split; [lia|]. split; [exact S|]. split; [exact La|].
    apply (mt0_inv_of_g _ M). change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t') t')) with (-
      RtDeflate14.d_wrap t'). lia.
  - apply em_core_b0_of_w; [|exact B].
    destruct (e0_all s He) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L).
    destruct Hrel as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G0 & _) & _).
    destruct D as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & _) & _).
    rewrite Ecf in G1. lia.
Qed.
