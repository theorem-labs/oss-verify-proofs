(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.DMatchDefsG — B1 (            ,           ): the matching-side definitions at EVERY geometry
    the harness picks, beside [DMatchDefs]'s (window 15, memory level 8) ones.

    The parameter form is the one agreed with mmap-port (       /       ): the window bits [w] (9..15, D3Geom's
    [d3_w]), the memory level [m] (1..9) and the wrap (0, 1 or 2, D3Geom's [d3_wrap]).

    - [cf_geom_g wrap level w m st]: the geometry [defl_init2] builds; [DMatchDefs.cf_geom_s] is its case
      (15, 8) by [reflexivity] ([cf_geom_s_g]).
    - [mt_inv_g w m t]: [DMatchDefs.mt_inv] with its four pinned fields generalized:
      [mt_cfg] (the geometry at (w, m)), [mt_wrap] (wrap 0 too: raw), [mt_win] / [mt_hw] (up to the window
      size 2 * 2 ^ w, not 65536); every other field verbatim and in the same order.  B4 (          ): the old
      [mt_inlen] (the whole input below 2^32) is replaced, in the same position, by [mtg_blk] ([blk_ok], the open
      block's reach), so the invariant holds at every input size.
    - [mt_inv_g_15_8]: [mt_inv t <-> mt_inv_g 15 8 t /\ (wrap 1 or 2)], so every statement over [mt_inv] is a
      corollary of one over [mt_inv_g], and no consumer of [mt_inv] moves.

    ADDITIVE: [DMatchDefs] is not edited; this file only Requires it.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.RiskIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. The geometry at (w, m) *)
Definition cf_geom_g (wrap level w m strategy : Z) : Chunk.DeflGeom := Chunk.defl_geom_wrap wrap level w m strategy.

Lemma cf_geom_s_g : forall wrap level st, cf_geom_s wrap level st = cf_geom_g wrap level 15 8 st.
Proof. reflexivity. Qed.

(** the harness's ranges *)
Definition geom_ok (w m : Z) : Prop := 9 <= w <= 15 /\ 1 <= m <= 9.

(** ** 2. The matching-side invariant at (w, m) *)
Record mt_inv_g (w m : Z) (t : RtDeflate14.DSt) : Prop := mkMtInvG {
  mtg_geom   : geom_ok w m;
  mtg_level  : 0 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9;
  mtg_cfg    : RtDeflate14.d_cfg t = cf_geom_g (RtDeflate14.d_wrap t) (Chunk.dg_level (RtDeflate14.d_cfg t)) w m
    (Chunk.dg_strategy (RtDeflate14.d_cfg t));
  mtg_wrap   : 0 <= RtDeflate14.d_wrap t <= 2;
  mtg_rb     : rb_ok t;
  mtg_ms     : RiskIface.ms_inv t;
  mtg_fast   : Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 -> RiskIface.ms_fast_inv t;
  mtg_slow   : 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> RiskIface.ms_slow_inv t;
  mtg_win    : forall i, 0 <= i < 2 * 2 ^ w -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  mtg_ma     : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0
               \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
                 t));
  mtg_ml     : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) <= 258 /\ 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls
    t) <= 258;
  mtg_bs     : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  mtg_hw     : 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= 2 * 2 ^ w;
  mtg_slid   : exists slid, 0 <= slid
               /\ Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                  = slid + RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
               /\ 0 <= slid + RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
               /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 0 <= slid +
                 RtDeflate14.ls_matchstart (RtDeflate14.d_ls t))
               /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
                   RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t));
  (* B4: the open block's reach ([DMatchDefs.blk_ok]) and this call's input below 2^32 - 2^16 (as
     [DMatchDefs.mt_blk]); was [mtg_inlen], the whole input below 2^32 *)
  mtg_blk    : blk_ok t /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + 2 ^ 16 < 2 ^ 32;
  mtg_pend   : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 1 <= RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t);
  mtg_strat  : cf_strat (Chunk.dg_strategy (RtDeflate14.d_cfg t))
}.

(** ** 3. Today's invariant is the case (15, 8) with wrap 1 or 2 *)
Lemma mt_inv_g_15_8 : forall t, mt_inv t <-> mt_inv_g 15 8 t /\ (RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2).
Proof.
  intros t. split.
  - intros H. split; [|exact (mt_wrap _ H)].
    constructor.
    + unfold geom_ok. lia.
    + exact (mt_level _ H).
    + rewrite <- cf_geom_s_g. exact (mt_cfg _ H).
    + pose proof (mt_wrap _ H). lia.
    + exact (mt_rb _ H).
    + exact (mt_ms _ H).
    + exact (mt_fast _ H).
    + exact (mt_slow _ H).
    + intros i Hi. apply (mt_win _ H). change (2 * 2 ^ 15) with 65536 in Hi. exact Hi.
    + exact (mt_ma _ H).
    + exact (mt_ml _ H).
    + exact (mt_bs _ H).
    + change (2 * 2 ^ 15) with 65536. exact (mt_hw _ H).
    + exact (mt_slid _ H).
    + exact (mt_blk _ H).
    + exact (mt_pend _ H).
    + exact (mt_strat _ H).
  - intros [H Hw]. constructor.
    + exact (mtg_level _ _ _ H).
    + rewrite cf_geom_s_g. exact (mtg_cfg _ _ _ H).
    + exact Hw.
    + exact (mtg_rb _ _ _ H).
    + exact (mtg_ms _ _ _ H).
    + exact (mtg_fast _ _ _ H).
    + exact (mtg_slow _ _ _ H).
    + intros i Hi. apply (mtg_win _ _ _ H). change (2 * 2 ^ 15) with 65536. exact Hi.
    + exact (mtg_ma _ _ _ H).
    + exact (mtg_ml _ _ _ H).
    + exact (mtg_bs _ _ _ H).
    + pose proof (mtg_hw _ _ _ H) as X. change (2 * 2 ^ 15) with 65536 in X. exact X.
    + exact (mtg_slid _ _ _ H).
    + exact (mtg_blk _ _ _ H).
    + exact (mtg_pend _ _ _ H).
    + exact (mtg_strat _ _ _ H).
Qed.

Lemma mt_inv_to_g : forall t, mt_inv t -> mt_inv_g 15 8 t.
Proof. intros t H. exact (proj1 (proj1 (mt_inv_g_15_8 t) H)). Qed.

(** ** 4. The frame lemma at (w, m), as [DMatchDefs.mt_inv_frame] *)
Lemma mt_inv_g_frame : forall w m t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_ls t' =
    RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_done (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) ->
  mt_inv_g w m t -> mt_inv_g w m t'.
Proof.
  intros w m t t' Hc Hw Hl Hi Hd Ht Hs H.
  pose proof (rb_ok_frame t t' Hw Hi Ht (mtg_rb _ _ _ H)) as Hrb.
  pose proof (ms_inv_frame t t' Hc Hl (mtg_ms _ _ _ H)) as Hms.
  pose proof (conj (blk_ok_frame t t' Hl Hs (proj1 (mtg_blk _ _ _ H))) (proj2 (mtg_blk _ _ _ H))) as Hbk.
  pose proof H as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17].
  constructor; unfold RiskIface.ms_fast_inv, RiskIface.ms_slow_inv in *; rewrite ?Hc, ?Hw, ?Hl, ?Hi, ?Hd; assumption.
Qed.

(** ** 5. B4: what the block field gives ([DMatchDefs.flush_pending_symnext]: a flush_pending keeps the count) *)

(** The two bounds S5's flush entry reads ([DEmitDefs.fb_lz]): the open block is short, and [block_start] is far
    from [long]'s floor: at most [86 * 3 * 2^15 + 1 + 65536] bytes, below [2^24 = 16777216]. *)
Lemma mtg_blk_range : forall w m t, mt_inv_g w m t ->
  0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= 16777216
  /\ - 16777216 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t).
Proof.
  intros w m t H.
  pose proof (mtg_bs _ _ _ H) as Hbs. pose proof (mtg_ma _ _ _ H) as Hma.
  destruct (mtg_blk _ _ _ H) as ((S1 & S2) & _).
  pose proof (mtg_ms _ _ _ H) as Hms.
  pose proof (RiskIface.mi_str _ Hms) as Hss. pose proof (RiskIface.mi_room _ Hms) as Hrm.
  pose proof (RiskIface.mi_look _ Hms) as Hla.
  pose proof (RiskIface.mi_winsize _ Hms) as Hwz. pose proof (RiskIface.mi_wsize _ Hms) as Hws.
  assert (E15 : 2 ^ 15 = 32768) by reflexivity. rewrite E15 in S1.
  lia.
Qed.
