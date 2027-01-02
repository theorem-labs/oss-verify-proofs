(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallH — J2-M4 (b): the zlib header between calls, with symbols pending (            ,           )

    [DZHeader.pair_zlib_header] (port-small's pair D9) needs [sym_next = 0]: S5's symbols live in [pending_buf] at
    [lit_bufsize + i], and the pair keeps [sym_rel] only when there are none.  Between calls a state at INIT_STATE has
    an empty queue when the header runs (the entry drain emptied it, or it was empty), so the header's [put_byte]s
    write [pending_buf[0..5]], below [lit_bufsize >= 2048]: the symbols are never touched.  This file is DZHeader's
    chain with that side condition in place of [sym_next = 0] (DZHeader is not edited), plus the [em_core_b] side:
    the header keeps [em_core_b] whatever [sym_next] is. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.CompressModel
  ubsan_halts.Z.RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC
  Core.Bridge.IRelCallE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The relation side                                                     *)
(* ------------------------------------------------------------------------- *)

(** [DZHeader.dst_rel_bw4] with the queue below the symbol area in place of [sym_next = 0]. *)
Lemma dst_rel_bw4_g : forall s s' t ts' pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s'
    <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  bw4 s s' -> tbw (RtDeflate14.d_ts t) ts' -> bw_rel s' (PngModel.Trees.ts_bw ts') ->
  dst_rel s' (RtDeflate14.setD_ts ts' t) pre_out pre_in.
Proof.
  intros s s' t ts' pre_out pre_in (Hg & Hlz & Hbw & Hsym & Htr & Hst) Hq F T Hb.
  pose proof (bw4_proj _ _ F) as (Epo & Est & Ew & Esn).
  assert (Hpo0 : 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s) by (destruct Hbw as ((Hx & _) & _); exact Hx).
  destruct F as (E & Lpb & Pge & G).
  assert (Gs : forall i, 0 <= i -> arr_get (ubsan_halts.Z.DeflateState.ds_pending_buf s')
    (ubsan_halts.Z.DeflateState.ds_lit_bufsize s + i)
                                   = arr_get (ubsan_halts.Z.DeflateState.ds_pending_buf s)
                                     (ubsan_halts.Z.DeflateState.ds_lit_bufsize s + i)).
  { intros i Hi. apply G. right. lia. }
  unfold tbw in T. rewrite T.
  revert Hb. generalize (PngModel.Trees.ts_bw ts'). intros b Hb.
  unfold dst_rel. cbn [RtDeflate14.d_ts RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_status
    RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.setD_ts].
  split; [|split; [|split; [cbn [PngModel.Trees.ts_bw PngModel.Trees.set_bw]; exact Hb|split; [|split]]]].
  - revert Hg. unfold geom_rel. cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush
    RtDeflate14.setD_ts].
    rewrite E. unfold set4. s5bw. rewrite Lpb. exact (fun H => H).
  - revert Hlz. unfold lz_rel. cbn [RtDeflate14.d_ls RtDeflate14.setD_ts]. rewrite E. unfold set4. s5bw. exact (fun H =>
    H).
  - revert Hsym. unfold sym_rel, ubsan_halts.Z.DeflateState.sym_buf_get. cbn [RtDeflate14.d_ts RtDeflate14.setD_ts
    PngModel.Trees.ts_symnext PngModel.Trees.ts_symbuf PngModel.Trees.set_bw].
    rewrite E. unfold set4. s5bw. rewrite Lpb.
    intros (H1 & H2 & H3 & H4 & H5). split; [exact H1|]. split; [exact H2|].
    split; [intros i Hi; rewrite Gs by lia; exact (H3 i Hi)|].
    split; [exact H4 | intros _; exact Hq].
  - revert Htr. unfold tree_rel.
    cbn [RtDeflate14.d_ts RtDeflate14.setD_ts PngModel.Trees.ts_trees PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
      PngModel.Trees.ts_depth PngModel.Trees.ts_maxcode PngModel.Trees.ts_heaplen
         PngModel.Trees.ts_heapmax PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches
           PngModel.Trees.set_bw].
    rewrite E. unfold set4. s5bw. exact (fun H => H).
  - revert Hst. unfold strm_rel. cbn [RtDeflate14.d_strm RtDeflate14.setD_ts]. rewrite Est. exact (fun H => H).
Qed.

(** [DZHeader.hrel], plus: the queue stays below the symbol area of the start state. *)
Definition hrel_g (s0 : ubsan_halts.Z.DeflateState.deflate_state) (ts0 : PngModel.Trees.TSt) (s :
  ubsan_halts.Z.DeflateState.deflate_state) (ts : PngModel.Trees.TSt) (k : Z) : Prop :=
  hrel s0 ts0 s ts k /\ ubsan_halts.Z.DeflateState.ds_pending s + k <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s0.

Lemma hrel_g_start : forall s ts k, bw_rel s (PngModel.Trees.ts_bw ts) -> room s k ->
  ubsan_halts.Z.DeflateState.ds_pending s + k <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s ->
  hrel_g s ts s ts k.
Proof. intros s ts k Hb Hr Hl. split; [apply hrel_start; assumption | exact Hl]. Qed.

Lemma hrel_g_putShortMSB : forall s0 ts0 s ts k b b', 0 <= k ->
  hrel_g s0 ts0 s ts (k + 2) ->
  Base.u8 (Z.shiftr b 8) = Base.u8 (Z.shiftr b' 8) -> Base.u8 (Z.land b 255) = Base.u8 (Z.land b' 255) ->
  hrel_g s0 ts0 (ubsan_halts.Z.DeflateLz.putShortMSB s b) (RtDeflate14.putShortMSB b' ts) k.
Proof.
  intros s0 ts0 s ts k b b' Hk [H Hl] E1 E2. split; [exact (hrel_putShortMSB s0 ts0 s ts k b b' Hk H E1 E2)|].
  destruct (psm_facts s b) as (_ & _ & P & _). rewrite P. lia.
Qed.

Lemma hdr_finish_g : forall s t pre_out pre_in X TS,
  dst_rel s t pre_out pre_in -> fp_ok s -> hrel_g s (RtDeflate14.d_ts t) X TS 2 ->
  dst_rel (ubsan_halts.Z.DeflateState.set_status (ubsan_halts.Z.DeflateState.set_strm X
    (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm X) ubsan_halts.Z.DeflateLz.adler32_init))
    ubsan_halts.Z.DeflateState.BUSY_STATE)
          (RtDeflate14.setD_status ubsan_halts.Z.DeflateState.BUSY_STATE
             (RtDeflate14.setD_strm (RtDeflate14.setZ_adler ubsan_halts.Z.DeflateLz.adler32_init (RtDeflate14.d_strm t))
               (RtDeflate14.setD_ts TS t))) pre_out pre_in
  /\ room (ubsan_halts.Z.DeflateState.set_status (ubsan_halts.Z.DeflateState.set_strm X
    (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm X) ubsan_halts.Z.DeflateLz.adler32_init))
    ubsan_halts.Z.DeflateState.BUSY_STATE) 2
  /\ fp_ok (ubsan_halts.Z.DeflateState.set_status (ubsan_halts.Z.DeflateState.set_strm X
    (ubsan_halts.Z.DeflateState.cset_adler (ubsan_halts.Z.DeflateState.ds_strm X) ubsan_halts.Z.DeflateLz.adler32_init))
    ubsan_halts.Z.DeflateState.BUSY_STATE).
Proof.
  intros s t pre_out pre_in X TS Hrel Hok ((F & T & B & R) & Hl).
  assert (Hq : ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending X <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s).
  { destruct R as (Hpo & _). destruct (bw4_proj _ _ F) as (Epo & _). rewrite <- Epo, Hpo. lia. }
  pose proof (dst_rel_bw4_g _ _ _ _ _ _ Hrel Hq F T B) as H1.
  pose proof (fp_ok_bw4 _ _ F Hok) as Hok1.
  split; [apply dst_rel_hdr_finish; exact H1|].
  unfold room, fp_ok in *. autorewrite with s5f_status s5f_strm s5c_adler.
  split; [exact R | exact Hok1].
Qed.

(** [DZHeader.pair_zhdr_st] without [sym_next = 0]. *)
Lemma pair_zhdr_st_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 8 -> ubsan_halts.Z.DeflateState.ds_pending s + 8 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> fp_ok s ->
  dst_rel (ubsan_halts.Z.DeflateSafe.zhdr_st s) (RtDeflate14.zlib_header t) pre_out pre_in
  /\ room (ubsan_halts.Z.DeflateSafe.zhdr_st s) 2 /\ fp_ok (ubsan_halts.Z.DeflateSafe.zhdr_st s).
Proof.
  intros s t pre_out pre_in Hrel Hroom Hl Hok.
  pose proof Hrel as (Hg & Hlz & Hbw & _ & _ & Hst).
  destruct Hg as (Glv & Gst & Gwb & _).
  destruct Hlz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lss & _).
  destruct Hst as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sad & _).
  destruct Hroom as (Hpo & Hr).
  unfold ubsan_halts.Z.DeflateSafe.zhdr_st, RtDeflate14.zlib_header. cbv zeta.
  rewrite <- Glv, <- Gst, <- Gwb, <- Lss, Sad.
  match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?h] =>
    match goal with |- context [RtDeflate14.putShortMSB ?h' (RtDeflate14.d_ts t)] =>
      assert (Eh : h' = h) by (rewrite <- Z.add_sub_assoc; reflexivity); rewrite Eh; clear Eh end end.
  match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?h] => set (h5 := h) end.
  clearbody h5.
  destruct (putShortMSB_strstart_strm s h5) as (Ess & Est). rewrite Ess, Est.
  match goal with |- context [RtDeflate14.setD_status ?x _] => change x with ubsan_halts.Z.DeflateState.BUSY_STATE end.
  match goal with |- context [RtDeflate14.setZ_adler ?a _] => change a with ubsan_halts.Z.DeflateLz.adler32_init end.
  destruct (negb (ubsan_halts.Z.DeflateState.ds_strstart s =? 0)); cbv beta iota;
    (eapply hdr_finish_g; [exact Hrel | exact Hok |]).
  - apply hrel_g_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_g_putShortMSB; [lia| |apply u8_shiftr8_wrap32|apply u8_land_wrap32].
    apply hrel_g_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_g_start; [exact Hbw| split; [exact Hpo | lia] | lia].
  - apply hrel_g_putShortMSB; [lia| |reflexivity|reflexivity].
    apply hrel_g_start; [exact Hbw| split; [exact Hpo | lia] | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The em_core_b side                                                    *)
(* ------------------------------------------------------------------------- *)

(** The facts the drain lemmas read off [em_core_b]. *)
(** The facts the drain lemmas read off [em_core_b_w]. *)
Lemma em_core_b_facts_g : forall s, em_core_b_w s ->
  flush_room s /\ fp_ok s /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s < 2 ^ 32
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 64.
Proof.
  intros s [[Hc0 _] (Q1 & Q2 & Q3 & Q4)].
  assert (Hbv : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7) by exact (ecw_biv _ Hc0).
  assert (Ha : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32) by exact
    (ecw_aout _ Hc0).
  assert (Ht : 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)) by exact (ecw_tout _
    Hc0).
  assert (Hr : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64)
    by exact (ecw_room _ Hc0).
  assert (Hpbl : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s *
    4) by exact (ecw_pbl _ Hc0).
  assert (Hlbs : 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768) by exact (ecw_lbs _ Hc0).
  split; [left; lia|]. split; [unfold fp_ok; lia|]. split; [exact Hbv|]. split; [exact Q1|]. split; [lia|].
  split; [exact Q4 | lia].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply mt_inv_to_g; eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption) ].

Lemma em_core_b_facts : forall s, em_core_b s ->
  flush_room s /\ fp_ok s /\ 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 /\ 0 <=
    ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s < 2 ^ 32
  /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 64.
Proof.
  intros. first [ eapply em_core_b_facts_g; via_g_close
    | apply s5_geom_of_g; eapply em_core_b_facts_g; via_g_close ].
Qed.

(** [em_inv]'s symbol fields read only [pending_buf] at [lit_bufsize + k], [k >= 0]. *)
Lemma freq_hist_transfer : forall z z', ubsan_halts.Z.DeflateOverlay.nsym z' = ubsan_halts.Z.DeflateOverlay.nsym z ->
  (forall j, 0 <= j -> ubsan_halts.Z.DeflateOverlay.sym_lcode z' j = ubsan_halts.Z.DeflateOverlay.sym_lcode z j) ->
  (forall j, 0 <= j -> ubsan_halts.Z.DeflateOverlay.sym_isdist z' j = ubsan_halts.Z.DeflateOverlay.sym_isdist z j) ->
  (forall j, 0 <= j -> ubsan_halts.Z.DeflateOverlay.sym_dcode z' j = ubsan_halts.Z.DeflateOverlay.sym_dcode z j) ->
  ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc z' = ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc z ->
    ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc z' = ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc z ->
  ubsan_halts.Z.DeflateState.ds_bl_tree_fc z' = ubsan_halts.Z.DeflateState.ds_bl_tree_fc z ->
  ubsan_halts.Z.DeflateOverlay.freq_hist z -> ubsan_halts.Z.DeflateOverlay.freq_hist z'.
Proof.
  intros z z' En Ec Ei Ed E1 E2 E3 (H1 & H2 & H3). unfold ubsan_halts.Z.DeflateOverlay.freq_hist. rewrite En, E1, E2,
    E3.
  split; [|split].
  - intros c Hc. rewrite (H1 c Hc). f_equal. apply RefDeflSafeZ.zsum_ext. intros i Hi. rewrite Ec by lia. reflexivity.
  - intros d Hd. rewrite (H2 d Hd). apply RefDeflSafeZ.zsum_ext. intros i Hi. rewrite Ei, Ed by lia. reflexivity.
  - exact H3.
Qed.
Lemma em_inv_set_pb_g_g : forall z pb, em_inv_w z -> arr_len pb = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf z)
  ->
  (forall i, 0 <= i < arr_len pb -> 0 <= arr_get pb i < 256) ->
  (forall k, 0 <= k -> arr_get pb (ubsan_halts.Z.DeflateState.ds_lit_bufsize z + k) = arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf z) (ubsan_halts.Z.DeflateState.ds_lit_bufsize z + k)) ->
  em_inv_w (ubsan_halts.Z.DeflateState.set_pending_buf z pb).
Proof.
  intros z pb [H Hn] Hl Hb Hk.
  assert (G : forall k, 0 <= k -> ubsan_halts.Z.DeflateState.sym_buf_get (ubsan_halts.Z.DeflateState.set_pending_buf z
    pb) k = ubsan_halts.Z.DeflateState.sym_buf_get z k).
  { intros k Hk0. unfold ubsan_halts.Z.DeflateState.sym_buf_get. autorewrite with s5f_pending_buf. apply Hk. exact Hk0.
    }
  assert (Glc : forall sx, 0 <= sx ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc
    (ubsan_halts.Z.DeflateState.set_pending_buf z pb) sx =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc z sx).
  { intros sx Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc.
    apply G. lia. }
  assert (Gd : forall sx, 0 <= sx ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist
    (ubsan_halts.Z.DeflateState.set_pending_buf z pb) sx =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist z sx).
  { intros sx Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_d0,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_d1. rewrite !G by lia.
    reflexivity. }
  assert (Gn : ubsan_halts.Z.DeflateOverlay.nsym (ubsan_halts.Z.DeflateState.set_pending_buf z pb) =
    ubsan_halts.Z.DeflateOverlay.nsym z).
  { unfold ubsan_halts.Z.DeflateOverlay.nsym. autorewrite with s5f_pending_buf. reflexivity. }
  split; [|rewrite Gn; exact Hn].
  destruct H. constructor.
  - exact ecw_level.
  - exact ecw_strategy.
  - exact ecw_dt.
  - exact ecw_lbs.
  - exact ecw_lbs2.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ecw_pbl.
  - exact ecw_symend.
  - exact ecw_pending.
  - exact ecw_pout.
  - exact ecw_biv.
  - exact ecw_bib.
  - autorewrite with s5f_pending_buf. exact Hb.
  - exact ecw_tout.
  - exact ecw_aout.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ecw_room.
  - exact ecw_sn.
  - exact ecw_nsym.
  - intros j Hj. rewrite Gn in Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_okb. rewrite Glc, Gd by lia. exact (ecw_syms
    j Hj).
  - apply (freq_hist_transfer z); [exact Gn | | | | reflexivity | reflexivity | reflexivity | exact ecw_hist].
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_lcode. rewrite Gd, Glc by lia. reflexivity.
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_isdist. rewrite Gd by lia. reflexivity.
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_dcode. rewrite Gd by lia. reflexivity.
  - exact ecw_optlen.
  - exact ecw_statlen.
  - exact ecw_tl.
  - exact ecw_fc.
  - exact ecw_dl.
  - exact ecw_depth.
  - exact ecw_blc.
Qed.
Lemma em_core_b_put_byte_g_g : forall s c, em_core_b_w s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 1 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b_w
    (ubsan_halts.Z.DeflateState.put_byte s c).
Proof.
  intros s c [Hc (Q1 & Q2 & Q3 & Q4)] Hpo Hroom.
  pose proof Hc as [Hc0 _].
  assert (Hpbl : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s *
    4) by exact (ecw_pbl _ Hc0).
  assert (Hlbs : 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768) by exact (ecw_lbs _ Hc0).
  assert (E : ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out
    (ubsan_halts.Z.DeflateState.put_byte s c) 0) 0
              = ubsan_halts.Z.DeflateState.set_pending_buf (ubsan_halts.Z.DeflateState.set_pending
                (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0)
                                   (arr_set (ubsan_halts.Z.DeflateState.ds_pending_buf s)
                                     (ubsan_halts.Z.DeflateState.ds_pending s) (wrap8 c))) by reflexivity.
  constructor.
  - rewrite E. apply em_inv_set_pb_g_g; [exact Hc | apply arr_len_set | |].
    + intros i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
      destruct ((ubsan_halts.Z.DeflateState.ds_pending s =? i) && arr_inb (ubsan_halts.Z.DeflateState.ds_pending_buf s)
        (ubsan_halts.Z.DeflateState.ds_pending s)); [apply wrap8_range|].
      exact (ecw_pbb _ Hc0 i Hi).
    + intros k Hk. autorewrite with s5f_pending s5f_pending_out. apply arr_get_set_other. lia.
  - unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_out s5f_pending_buf.
    rewrite arr_len_set.
    split; [lia|]. split; [lia|]. split; [lia|]. intros F. lia.
Qed.
Lemma em_core_b_psm_g_g : forall s b, em_core_b_w s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 2 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b_w
    (ubsan_halts.Z.DeflateLz.putShortMSB s b).
Proof.
  intros s b B Hpo Hroom. unfold ubsan_halts.Z.DeflateLz.putShortMSB. cbv zeta.
  apply em_core_b_put_byte_g_g.
  - apply em_core_b_put_byte_g_g; [exact B | exact Hpo | lia].
  - exact Hpo.
  - unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. lia.
Qed.

Lemma em_inv_set_pb_g : forall z pb, em_inv z -> arr_len pb = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf z) ->
  (forall i, 0 <= i < arr_len pb -> 0 <= arr_get pb i < 256) ->
  (forall k, 0 <= k -> arr_get pb (ubsan_halts.Z.DeflateState.ds_lit_bufsize z + k) = arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf z) (ubsan_halts.Z.DeflateState.ds_lit_bufsize z + k)) ->
  em_inv (ubsan_halts.Z.DeflateState.set_pending_buf z pb).
Proof.
  intros z pb [H Hn] Hl Hb Hk.
  assert (G : forall k, 0 <= k -> ubsan_halts.Z.DeflateState.sym_buf_get (ubsan_halts.Z.DeflateState.set_pending_buf z
    pb) k = ubsan_halts.Z.DeflateState.sym_buf_get z k).
  { intros k Hk0. unfold ubsan_halts.Z.DeflateState.sym_buf_get. autorewrite with s5f_pending_buf. apply Hk. exact Hk0.
    }
  assert (Glc : forall sx, 0 <= sx ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc
    (ubsan_halts.Z.DeflateState.set_pending_buf z pb) sx =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc z sx).
  { intros sx Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_lc.
    apply G. lia. }
  assert (Gd : forall sx, 0 <= sx ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist
    (ubsan_halts.Z.DeflateState.set_pending_buf z pb) sx =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist z sx).
  { intros sx Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_dist,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_d0,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.CompressModel.sym_d1. rewrite !G by lia.
    reflexivity. }
  assert (Gn : ubsan_halts.Z.DeflateOverlay.nsym (ubsan_halts.Z.DeflateState.set_pending_buf z pb) =
    ubsan_halts.Z.DeflateOverlay.nsym z).
  { unfold ubsan_halts.Z.DeflateOverlay.nsym. autorewrite with s5f_pending_buf. reflexivity. }
  split; [|rewrite Gn; exact Hn].
  destruct H. constructor.
  - exact ec_level.
  - exact ec_strategy.
  - exact ec_dt.
  - exact ec_lbs.
  - exact ec_lbs2.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ec_pbl.
  - exact ec_symend.
  - exact ec_pending.
  - exact ec_pout.
  - exact ec_biv.
  - exact ec_bib.
  - autorewrite with s5f_pending_buf. exact Hb.
  - exact ec_tout.
  - exact ec_aout.
  - autorewrite with s5f_pending_buf. rewrite Hl. exact ec_room.
  - exact ec_sn.
  - exact ec_nsym.
  - intros j Hj. rewrite Gn in Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_okb. rewrite Glc, Gd by lia. exact (ec_syms j
    Hj).
  - apply (freq_hist_transfer z); [exact Gn | | | | reflexivity | reflexivity | reflexivity | exact ec_hist].
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_lcode. rewrite Gd, Glc by lia. reflexivity.
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_isdist. rewrite Gd by lia. reflexivity.
    + intros j Hj. unfold ubsan_halts.Z.DeflateOverlay.sym_dcode. rewrite Gd by lia. reflexivity.
  - exact ec_optlen.
  - exact ec_statlen.
  - exact ec_tl.
  - exact ec_fc.
  - exact ec_dl.
  - exact ec_depth.
  - exact ec_blc.
Qed.

Lemma em_core_b_put_byte_g : forall s c, em_core_b s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 1 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b
    (ubsan_halts.Z.DeflateState.put_byte s c).
Proof.
  intros s c [Hc (Q1 & Q2 & Q3 & Q4)] Hpo Hroom.
  pose proof Hc as [Hc0 _].
  assert (Hpbl : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s *
    4) by exact (ec_pbl _ Hc0).
  assert (Hlbs : 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768) by exact (ec_lbs _ Hc0).
  assert (E : ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out
    (ubsan_halts.Z.DeflateState.put_byte s c) 0) 0
              = ubsan_halts.Z.DeflateState.set_pending_buf (ubsan_halts.Z.DeflateState.set_pending
                (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0)
                                   (arr_set (ubsan_halts.Z.DeflateState.ds_pending_buf s)
                                     (ubsan_halts.Z.DeflateState.ds_pending s) (wrap8 c))) by reflexivity.
  constructor.
  - rewrite E. apply em_inv_set_pb_g; [exact Hc | apply arr_len_set | |].
    + intros i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
      destruct ((ubsan_halts.Z.DeflateState.ds_pending s =? i) && arr_inb (ubsan_halts.Z.DeflateState.ds_pending_buf s)
        (ubsan_halts.Z.DeflateState.ds_pending s)); [apply wrap8_range|].
      exact (ec_pbb _ Hc0 i Hi).
    + intros k Hk. autorewrite with s5f_pending s5f_pending_out. apply arr_get_set_other. lia.
  - unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_out s5f_pending_buf.
    rewrite arr_len_set.
    split; [lia|]. split; [lia|]. split; [lia|]. intros F. lia.
Qed.

Lemma psm_lbs : forall s b, ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateLz.putShortMSB s b) =
  ubsan_halts.Z.DeflateState.ds_lit_bufsize s.
Proof. intros s b. reflexivity. Qed.
(** The header's state before its flush is in [em_core_b_w], whatever [sym_next] is. *)
Lemma em_core_b_zhdr_g_g : forall s, em_inv_w s -> em_core_b_w (ubsan_halts.Z.DeflateSafe.zhdr_st s).
Proof.
  intros s He. pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo. pose proof (ecw_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of_g s He) as B0.
  unfold ubsan_halts.Z.DeflateSafe.zhdr_st. cbv zeta.
  match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?b] =>
    pose proof (em_core_b_psm_g_g s b B0 Hpo ltac:(lia)) as B1;
    destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5);
    pose proof (psm_lbs s b) as L1;
    set (s1 := ubsan_halts.Z.DeflateLz.putShortMSB s b) in * end.
  rewrite F5.
  destruct (negb (ubsan_halts.Z.DeflateState.ds_strstart s =? 0)).
  - match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s1 ?b2) ?b3] =>
      pose proof (em_core_b_psm_g_g s1 b2 B1 ltac:(rewrite F2; exact Hpo) ltac:(rewrite F3, L1; lia)) as B2;
      destruct (psm_facts s1 b2) as (G1 & G2 & G3 & G4 & G5);
      pose proof (psm_lbs s1 b2) as L2;
      pose proof (em_core_b_psm_g_g (ubsan_halts.Z.DeflateLz.putShortMSB s1 b2) b3 B2 ltac:(rewrite G2, F2; exact Hpo)
                    ltac:(rewrite G3, L2, F3, L1; lia)) as B3;
      set (s3 := ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s1 b2) b3) in * end.
    apply em_core_b_set_status_g. apply em_core_b_set_adler_g. exact B3.
  - apply em_core_b_set_status_g. apply em_core_b_set_adler_g. exact B1.
Qed.
(** [DZHeader.pair_zlib_header] from [em_inv_w] (an empty queue), whatever [sym_next] is; the result is in [em_core_b_w]. *)
Theorem pair_zlib_header_g_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv_w s ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.zlib_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_zlib_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)).
Proof.
  intros s t pre_out pre_in Hrel He. cbv zeta.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs.
  destruct (em_core_b_facts_g s (em_core_b_of_g s He)) as (_ & Hok & _).
  destruct (pair_zhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) ltac:(lia) Hok)
    as (H1 & Hr1 & Hok1).
  pose proof (em_core_b_zhdr_g_g s He) as B1.
  destruct (em_core_b_facts_g _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b_fp_g _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_zlib_header_eq. cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.zhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (em_core_b_set_last_flush_g _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.

Lemma em_core_b_psm_g : forall s b, em_core_b s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending s + 2 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b
    (ubsan_halts.Z.DeflateLz.putShortMSB s b).
Proof.
  intros s b B Hpo Hroom. unfold ubsan_halts.Z.DeflateLz.putShortMSB. cbv zeta.
  apply em_core_b_put_byte_g.
  - apply em_core_b_put_byte_g; [exact B | exact Hpo | lia].
  - exact Hpo.
  - unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. lia.
Qed.

(** The header's state before its flush is in [em_core_b], whatever [sym_next] is. *)
Lemma em_core_b_zhdr_g : forall s, em_inv s -> em_core_b (ubsan_halts.Z.DeflateSafe.zhdr_st s).
Proof.
  intros s He. pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo. pose proof (ec_lbs _ Hc) as Hlbs.
  pose proof (em_core_b_of s He) as B0.
  unfold ubsan_halts.Z.DeflateSafe.zhdr_st. cbv zeta.
  match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?b] =>
    pose proof (em_core_b_psm_g s b B0 Hpo ltac:(lia)) as B1;
    destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5);
    pose proof (psm_lbs s b) as L1;
    set (s1 := ubsan_halts.Z.DeflateLz.putShortMSB s b) in * end.
  rewrite F5.
  destruct (negb (ubsan_halts.Z.DeflateState.ds_strstart s =? 0)).
  - match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s1 ?b2) ?b3] =>
      pose proof (em_core_b_psm_g s1 b2 B1 ltac:(rewrite F2; exact Hpo) ltac:(rewrite F3, L1; lia)) as B2;
      destruct (psm_facts s1 b2) as (G1 & G2 & G3 & G4 & G5);
      pose proof (psm_lbs s1 b2) as L2;
      pose proof (em_core_b_psm_g (ubsan_halts.Z.DeflateLz.putShortMSB s1 b2) b3 B2 ltac:(rewrite G2, F2; exact Hpo)
                    ltac:(rewrite G3, L2, F3, L1; lia)) as B3;
      set (s3 := ubsan_halts.Z.DeflateLz.putShortMSB (ubsan_halts.Z.DeflateLz.putShortMSB s1 b2) b3) in * end.
    apply em_core_b_set_status. apply em_core_b_set_adler. exact B3.
  - apply em_core_b_set_status. apply em_core_b_set_adler. exact B1.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

(** [DZHeader.pair_zlib_header] from [em_inv] (an empty queue), whatever [sym_next] is; the result is in [em_core_b]. *)
Theorem pair_zlib_header_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_inv s ->
  let t2 := RtDeflate14.flush_pending (RtDeflate14.zlib_header t) in
  let nz := negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t2))) =? 0) in
  dst_rel (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)) (if nz then RtDeflate14.setD_lastflush (-1) t2 else t2)
    pre_out pre_in
  /\ snd (ubsan_halts.Z.Deflate.deflate_zlib_header s) = (if nz then Some Z_OK else None)
  /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_zlib_header s)).
Proof.
  intros s t pre_out pre_in Hrel He. cbv zeta.
  pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo.
  pose proof (ec_pbl _ Hc) as Hpbl. pose proof (ec_lbs _ Hc) as Hlbs.
  destruct (em_core_b_facts s (em_core_b_of s He)) as (_ & Hok & _).
  destruct (pair_zhdr_st_g s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) ltac:(lia) Hok)
    as (H1 & Hr1 & Hok1).
  pose proof (em_core_b_zhdr_g s He) as B1.
  destruct (em_core_b_facts _ B1) as (_ & _ & F3 & F4 & F5 & F6 & F7).
  pose proof (dst_flush_pending_b _ _ _ _ H1 (or_intror Hr1) Hok1 F3 F4 F5 F6 F7) as H2.
  pose proof (em_core_b_fp _ B1) as B2.
  rewrite ubsan_halts.Z.DeflateSafe.deflate_zlib_header_eq. cbv zeta.
  revert H2 B2.
  generalize (ubsan_halts.Z.DeflateLz.flush_pending (ubsan_halts.Z.DeflateSafe.zhdr_st s)) as s2.
  generalize (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) as t2.
  intros t2 s2 H2 B2.
  rewrite (pend_zlen _ _ _ _ H2).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s2 =? 0)); cbn [fst snd].
  - split; [apply dst_rel_last_flush; exact H2|]. split; [reflexivity|]. exact (em_core_b_set_last_flush _ (-1) B2).
  - split; [exact H2|]. split; [reflexivity | exact B2].
Qed.
