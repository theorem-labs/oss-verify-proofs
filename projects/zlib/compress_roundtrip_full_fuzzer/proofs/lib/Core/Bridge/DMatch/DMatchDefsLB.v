(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                            with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DMatch.DMatchDefs — group M (deflate matching and window): the definitions
    [DMatchIface] states its pairs with.

    Kept apart from [DMatchIface] so that the proof files can import these
    definitions and [DMatchIface] can, once they are proved, re-export the
    proofs without a cycle.

    - [cf_geom level]: compress_fuzzer's geometry (zlib wrapper, windowBits 15,
      memLevel 8, default strategy), the one [defl_new level 8 15 8 0] builds.
    - [rb_ok t]: what [read_buf] needs of the stream (no checksum other than
      Adler-32, [total_in] does not wrap).
    - [mt_inv t]: the matching-side invariant, over RT's state only (the S5
      side of every fact follows through [IRelDefl.dst_rel]).  It contains
      group R's hash-chain and match invariants ([Risk/RiskIface.v]:
      [ms_inv], [ms_fast_inv], [ms_slow_inv]) and adds what the S5/RT
      lockstep needs besides: window bytes, the slide offset [slid] that
      bounds every position by the consumed input, and the stream bounds.
      It reads only [d_cfg], [d_wrap], [d_ls] and the input side of [d_strm]
      ([zs_in], [zs_done], [zs_totalin]), so any code that leaves those alone
      keeps it ([mt_inv_frame]); group D carries it from
      [DMatchIface.dm_entry] to the dispatch that way.

    Ownership: group M (pc-match).  Group D uses [mt_inv] only through
    [dm_entry], [mt_inv_frame], [mt_inv_fb_lz] and as a precondition, so its
    fields may grow (over the same components) without touching D. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.RiskIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** compress_fuzzer's geometry at [level]: w_size 32768 (window_size 65536),
    hash_size 32768, MAX_DIST = 32768 - 262 = 32506. *)
Definition cf_geom (level : Z) : Chunk.DeflGeom := Chunk.defl_geom_wrap 1 level 15 8 0.

(** J2-S1 / B0 (            ,                       item 7): the geometry with the wrapper and the strategy as
    parameters ([cf_geom level] is [cf_geom_s 1 level 0]), and the strategies the matching side covers: the default,
    Z_FILTERED and Z_FIXED.  All three take the level's own block function at [dispatch]; only deflate_slow's
    short-far-match gate and [tr_flush_block]'s tree choice read the strategy. *)
Definition cf_geom_s (wrap level strategy : Z) : Chunk.DeflGeom := Chunk.defl_geom_wrap wrap level 15 8 strategy.

(** J2 (            , D16-huff / D16-rle,           ): every strategy zlib accepts, 0 (default) .. 4 (Z_FIXED).
    Huffman-only and RLE take their own block functions at [dispatch] (MHuff, MRle); was
    [st = 0 \/ st = PngModel.Trees.Z_FILTERED \/ st = PngModel.Trees.Z_FIXED] (J2-S1). *)
Definition cf_strat (st : Z) : Prop := 0 <= st <= PngModel.Trees.Z_FIXED.

Lemma cf_geom_eq_s : forall level, cf_geom level = cf_geom_s 1 level 0.
Proof. reflexivity. Qed.

(** J2-G2 (g-residue): wrap 2 too (gzip; read_buf's CRC-32 arm is [BrCrc.br_crc32_upd]). *)
Definition rb_ok (t : RtDeflate14.DSt) : Prop :=
  (RtDeflate14.d_wrap t = 0 \/ RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2)
  /\ 0 <= RtDeflate14.zs_totalin (RtDeflate14.d_strm t)
  /\ RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) < 2 ^ 64.

(** The matching-side invariant.  Positions are window indices; [slid] (in
    [mt_slid]) is how far the window has slid over the consumed input, so
    [slid + p] is the input position of window index [p]. *)
Record mt_inv (t : RtDeflate14.DSt) : Prop := mkMtInv {
  mt_level : 0 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9;
  (** J2-G2 (g-residue): the zlib or the gzip wrapper, and the geometry built for it *)
  mt_cfg   : RtDeflate14.d_cfg t = cf_geom_s (RtDeflate14.d_wrap t) (Chunk.dg_level (RtDeflate14.d_cfg t))
    (Chunk.dg_strategy (RtDeflate14.d_cfg t));
  mt_wrap  : RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2;
  mt_rb    : rb_ok t;
  (** group R's invariants: hash chains point below [strstart], window
      room, and the pending match of each loop *)
  mt_ms    : RiskIface.ms_inv t;
  mt_fast  : Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 -> RiskIface.ms_fast_inv t;
  mt_slow  : 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> RiskIface.ms_slow_inv t;
  (** every window byte is a byte *)
  mt_win   : forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls t) i < 256;
  mt_ma    : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0
             \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
               t));
  mt_ml    : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) <= 258 /\ 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls
    t) <= 258;
  mt_bs    : RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t);
  mt_hw    : 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= 65536;
  (** block start and match start are real input positions at or before
      [strstart]: what makes S5's [wrap32]/[wrap64] readings of
      [strstart - match_start] and [strstart - block_start] exact *)
  mt_slid  : exists slid, 0 <= slid
             /\ Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                = slid + RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
             /\ 0 <= slid + RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
             (* J2-G2 batch (                      option A): match_start only while a match is pending, as
                zlib guarantees (it is junk until the first longest_match hit writes it) *)
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 0 <= slid +
               RtDeflate14.ls_matchstart (RtDeflate14.d_ls t))
             /\ (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
                 RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t));
  mt_inlen : Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm
    t)) < 2 ^ 32;
  (** a pending match (deflate_slow) was found at [strstart - 1], so
      [strstart >= 1]: what makes S5's [wrap32 (strstart + lookahead - 3)]
      (deflate_slow's [max_insert]) exact *)
  mt_pend  : Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) -> 1 <= RtDeflate14.ls_strstart
    (RtDeflate14.d_ls t);
  (** J2-S1: the strategy is an S1 strategy (last, so positional patterns over the older fields still fit) *)
  mt_strat : cf_strat (Chunk.dg_strategy (RtDeflate14.d_cfg t))
}.

Lemma rb_ok_frame : forall t t',
  RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  rb_ok t -> rb_ok t'.
Proof. intros t t' Hw Hi Ht (H1 & H2 & H3). unfold rb_ok. rewrite Hw, Hi, Ht. auto. Qed.

Lemma ms_inv_frame : forall t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_ls t' = RtDeflate14.d_ls t -> RiskIface.ms_inv t ->
    RiskIface.ms_inv t'.
Proof.
  intros t t' Hc Hl H. destruct H. constructor; rewrite ?Hc, ?Hl; assumption.
Qed.

Lemma mt_inv_frame : forall t t',
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t -> RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t -> RtDeflate14.d_ls t' =
    RtDeflate14.d_ls t ->
  RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_done (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) ->
  mt_inv t -> mt_inv t'.
Proof.
  intros t t' Hc Hw Hl Hi Hd Ht H. destruct H.
  pose proof (rb_ok_frame t t' Hw Hi Ht mt_rb0) as Hrb.
  pose proof (ms_inv_frame t t' Hc Hl mt_ms0) as Hms.
  constructor; unfold RiskIface.ms_fast_inv, RiskIface.ms_slow_inv in *; rewrite ?Hc, ?Hw, ?Hl, ?Hi, ?Hd; assumption.
Qed.
