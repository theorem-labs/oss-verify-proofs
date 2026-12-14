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
      It reads only [d_cfg], [d_wrap], [d_ls], the input side of [d_strm]
      ([zs_in], [zs_done], [zs_totalin]) and (B4) the symbol count
      [ts_symnext] of [d_ts], so any code that leaves those alone
      keeps it ([mt_inv_frame]); group D carries it from
      [DMatchIface.dm_entry] to the dispatch that way.

    Ownership: group M (pc-match).  Group D uses [mt_inv] only through
    [dm_entry], [mt_inv_frame], [mt_inv_fb_lz] and as a precondition, so its
    fields may grow (over the same components) without touching D. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.Risk Require RiskIface.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module RK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.Risk.RiskIface.

(** compress_fuzzer's geometry at [level]: w_size 32768 (window_size 65536),
    hash_size 32768, MAX_DIST = 32768 - 262 = 32506. *)
Definition cf_geom (level : Z) : RC.DeflGeom := RC.defl_geom_wrap 1 level 15 8 0.

(** J2-S1 / B0 (            ,                       item 7): the geometry with the wrapper and the strategy as
    parameters ([cf_geom level] is [cf_geom_s 1 level 0]), and the strategies the matching side covers: the default,
    Z_FILTERED and Z_FIXED.  All three take the level's own block function at [dispatch]; only deflate_slow's
    short-far-match gate and [tr_flush_block]'s tree choice read the strategy. *)
Definition cf_geom_s (wrap level strategy : Z) : RC.DeflGeom := RC.defl_geom_wrap wrap level 15 8 strategy.

(** J2 (            , D16-huff / D16-rle,           ): every strategy zlib accepts, 0 (default) .. 4 (Z_FIXED).
    Huffman-only and RLE take their own block functions at [dispatch] (MHuff, MRle); was
    [st = 0 \/ st = RT.Z_FILTERED \/ st = RT.Z_FIXED] (J2-S1). *)
Definition cf_strat (st : Z) : Prop := 0 <= st <= RT.Z_FIXED.

Lemma cf_geom_eq_s : forall level, cf_geom level = cf_geom_s 1 level 0.
Proof. reflexivity. Qed.

(** J2-G2 (g-residue): wrap 2 too (gzip; read_buf's CRC-32 arm is [BrCrc.br_crc32_upd]). *)
Definition rb_ok (t : RD.DSt) : Prop :=
  (RD.d_wrap t = 0 \/ RD.d_wrap t = 1 \/ RD.d_wrap t = 2)
  /\ 0 <= RD.zs_totalin (RD.d_strm t)
  /\ RD.zs_totalin (RD.d_strm t) + Chunk.zlen (RD.zs_in (RD.d_strm t)) < 2 ^ 64.

(** B4 (            ,           ): how far the open block reaches back, in place of the old bound on the whole
    input ([done + in < 2^32]).  S5's flush entry needs [0 <= strstart - block_start < 2^32] (RefDeflSafeFB's
    [fe_diff]); the block is bounded by its symbols, as S5's own [RefDeflSafeLF.xr_ext]: each symbol covers at most
    258 bytes and a pending lazy match one more ([86 * sym_next = 258 * nsym]).  deflate_stored (level 0) tallies
    no symbol and keeps its block inside the window, hence the window size as slack; every level shares one
    form, so a level change, a window slide and a read leave the field alone.  [sym_next] is bounded by the
    symbol buffer ([3 * (lit_bufsize - 1)], below [3 * 2^15]).  The only field of [mt_inv] / [mt_inv_g] that
    reads [d_ts], and only its [ts_symnext]. *)
Definition blk_ok (t : RD.DSt) : Prop :=
  0 <= RT.ts_symnext (RD.d_ts t) <= 3 * 2 ^ 15
  /\ RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)
     <= 86 * RT.ts_symnext (RD.d_ts t) + RD.ls_matchavail (RD.d_ls t) + RD.ls_windowsize (RD.d_ls t).

Lemma blk_ok_frame : forall t t',
  RD.d_ls t' = RD.d_ls t -> RT.ts_symnext (RD.d_ts t') = RT.ts_symnext (RD.d_ts t) ->
  blk_ok t -> blk_ok t'.
Proof. intros t t' Hl Hs H. unfold blk_ok in *. rewrite Hl, Hs. exact H. Qed.

(** A step whose slack does not shrink keeps the field: the block's reach grows by no more than the symbols, the
    pending flag and the window size grow (a slide moves [strstart] and [block_start] together; a read moves
    neither; a tally pays for its bytes; a flush empties the block). *)
Lemma blk_ok_step : forall t t',
  0 <= RT.ts_symnext (RD.d_ts t') <= 3 * 2 ^ 15 ->
  RD.ls_strstart (RD.d_ls t') - RD.ls_blockstart (RD.d_ls t')
    - 86 * RT.ts_symnext (RD.d_ts t') - RD.ls_matchavail (RD.d_ls t') - RD.ls_windowsize (RD.d_ls t')
  <= RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t)
    - 86 * RT.ts_symnext (RD.d_ts t) - RD.ls_matchavail (RD.d_ls t) - RD.ls_windowsize (RD.d_ls t) ->
  blk_ok t -> blk_ok t'.
Proof. intros t t' Hs Hd [_ H]. split; [exact Hs | lia]. Qed.

(** The five components the field reads, field by field. *)
Lemma blk_ok_ls : forall t t',
  RT.ts_symnext (RD.d_ts t') = RT.ts_symnext (RD.d_ts t) ->
  RD.ls_strstart (RD.d_ls t') = RD.ls_strstart (RD.d_ls t) ->
  RD.ls_blockstart (RD.d_ls t') = RD.ls_blockstart (RD.d_ls t) ->
  RD.ls_matchavail (RD.d_ls t') = RD.ls_matchavail (RD.d_ls t) ->
  RD.ls_windowsize (RD.d_ls t') = RD.ls_windowsize (RD.d_ls t) ->
  blk_ok t -> blk_ok t'.
Proof. intros t t' S1 S2 S3 S4 S5 H. unfold blk_ok in *. rewrite S1, S2, S3, S4, S5. exact H. Qed.

(** [flush_pending] moves bits only: the symbol count stays (every frame-lemma caller over a flush_pending). *)
Lemma flush_pending_symnext : forall t,
  RT.ts_symnext (RD.d_ts (RD.flush_pending t)) = RT.ts_symnext (RD.d_ts t).
Proof.
  intros t. unfold RD.flush_pending. cbv zeta.
  destruct (Z.eqb _ 0); reflexivity.
Qed.

(** The zlib header (with or without the preset-dictionary id) moves bits only. *)
Lemma zlib_header_symnext : forall t,
  RT.ts_symnext (RD.d_ts (RD.zlib_header t)) = RT.ts_symnext (RD.d_ts t).
Proof.
  intros t. unfold RD.zlib_header. cbv zeta.
  destruct (negb (Z.eqb (RD.ls_strstart (RD.d_ls t)) 0)); reflexivity.
Qed.

(** Right after a flush or at the entry ([block_start := strstart], no symbol), up to one pending-match byte. *)
Lemma blk_ok_flushed : forall t,
  RT.ts_symnext (RD.d_ts t) = 0 -> 0 <= RD.ls_windowsize (RD.d_ls t) ->
  RD.ls_strstart (RD.d_ls t) - RD.ls_blockstart (RD.d_ls t) <= RD.ls_matchavail (RD.d_ls t) ->
  blk_ok t.
Proof. intros t S W B. unfold blk_ok. rewrite S. change (2 ^ 15) with 32768. split; lia. Qed.

(** The matching-side invariant.  Positions are window indices; [slid] (in
    [mt_slid]) is how far the window has slid over the consumed input, so
    [slid + p] is the input position of window index [p]. *)
Record mt_inv (t : RD.DSt) : Prop := mkMtInv {
  mt_level : 0 <= RC.dg_level (RD.d_cfg t) <= 9;
  (** J2-G2 (g-residue): the zlib or the gzip wrapper, and the geometry built for it *)
  mt_cfg   : RD.d_cfg t = cf_geom_s (RD.d_wrap t) (RC.dg_level (RD.d_cfg t)) (RC.dg_strategy (RD.d_cfg t));
  mt_wrap  : RD.d_wrap t = 1 \/ RD.d_wrap t = 2;
  mt_rb    : rb_ok t;
  (** group R's invariants: hash chains point below [strstart], window
      room, and the pending match of each loop *)
  mt_ms    : RK.ms_inv t;
  mt_fast  : RC.dg_level (RD.d_cfg t) <= 3 -> RK.ms_fast_inv t;
  mt_slow  : 4 <= RC.dg_level (RD.d_cfg t) -> RK.ms_slow_inv t;
  (** every window byte is a byte *)
  mt_win   : forall i, 0 <= i < 65536 -> 0 <= RD.ls_window (RD.d_ls t) i < 256;
  mt_ma    : RD.ls_matchavail (RD.d_ls t) = 0
             \/ (RD.ls_matchavail (RD.d_ls t) = 1 /\ 1 <= RD.ls_strstart (RD.d_ls t));
  mt_ml    : 0 <= RD.ls_matchlen (RD.d_ls t) <= 258 /\ 0 <= RD.ls_prevlen (RD.d_ls t) <= 258;
  mt_bs    : RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t);
  mt_hw    : 0 <= RD.ls_highwater (RD.d_ls t) <= 65536;
  (** block start and match start are real input positions at or before
      [strstart]: what makes S5's [wrap32]/[wrap64] readings of
      [strstart - match_start] and [strstart - block_start] exact *)
  mt_slid  : exists slid, 0 <= slid
             /\ Chunk.zlen (RD.zs_done (RD.d_strm t))
                = slid + RD.ls_strstart (RD.d_ls t) + RD.ls_lookahead (RD.d_ls t)
             /\ 0 <= slid + RD.ls_blockstart (RD.d_ls t)
             (* J2-G2 batch (                      option A): match_start only while a match is pending, as
                zlib guarantees (it is junk until the first longest_match hit writes it) *)
             /\ (RC.MIN_MATCH <= RD.ls_matchlen (RD.d_ls t) -> 0 <= slid + RD.ls_matchstart (RD.d_ls t))
             /\ (RC.MIN_MATCH <= RD.ls_matchlen (RD.d_ls t) ->
                 RD.ls_matchstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t));
  (** B4: the open block's reach, and THIS call's input below [2^32 - 2^16] (was [mt_inlen], the whole input
      below 2^32).  The per-call half is zlib 1.3.1's own need in deflate_stored, which adds [left + avail_in] in
      32 bits (                             the PER-CALL form); a call only consumes [zs_in], and the harness's
      pieces are at most 65536 bytes (RtGluePlan.step_ok). *)
  mt_blk   : blk_ok t /\ Chunk.zlen (RD.zs_in (RD.d_strm t)) + 2 ^ 16 < 2 ^ 32;
  (** a pending match (deflate_slow) was found at [strstart - 1], so
      [strstart >= 1]: what makes S5's [wrap32 (strstart + lookahead - 3)]
      (deflate_slow's [max_insert]) exact *)
  mt_pend  : RC.MIN_MATCH <= RD.ls_matchlen (RD.d_ls t) -> 1 <= RD.ls_strstart (RD.d_ls t);
  (** J2-S1: the strategy is an S1 strategy (last, so positional patterns over the older fields still fit) *)
  mt_strat : cf_strat (RC.dg_strategy (RD.d_cfg t))
}.

Lemma rb_ok_frame : forall t t',
  RD.d_wrap t' = RD.d_wrap t ->
  RD.zs_in (RD.d_strm t') = RD.zs_in (RD.d_strm t) ->
  RD.zs_totalin (RD.d_strm t') = RD.zs_totalin (RD.d_strm t) ->
  rb_ok t -> rb_ok t'.
Proof. intros t t' Hw Hi Ht (H1 & H2 & H3). unfold rb_ok. rewrite Hw, Hi, Ht. auto. Qed.

Lemma ms_inv_frame : forall t t',
  RD.d_cfg t' = RD.d_cfg t -> RD.d_ls t' = RD.d_ls t -> RK.ms_inv t -> RK.ms_inv t'.
Proof.
  intros t t' Hc Hl H. destruct H. constructor; rewrite ?Hc, ?Hl; assumption.
Qed.

Lemma mt_inv_frame : forall t t',
  RD.d_cfg t' = RD.d_cfg t -> RD.d_wrap t' = RD.d_wrap t -> RD.d_ls t' = RD.d_ls t ->
  RD.zs_in (RD.d_strm t') = RD.zs_in (RD.d_strm t) ->
  RD.zs_done (RD.d_strm t') = RD.zs_done (RD.d_strm t) ->
  RD.zs_totalin (RD.d_strm t') = RD.zs_totalin (RD.d_strm t) ->
  RT.ts_symnext (RD.d_ts t') = RT.ts_symnext (RD.d_ts t) ->
  mt_inv t -> mt_inv t'.
Proof.
  intros t t' Hc Hw Hl Hi Hd Ht Hs H. destruct H.
  pose proof (rb_ok_frame t t' Hw Hi Ht mt_rb0) as Hrb.
  pose proof (ms_inv_frame t t' Hc Hl mt_ms0) as Hms.
  (* the goal's [zs_in t'] is rewritten to [zs_in t] below, so the per-call half is t's *)
  pose proof (conj (blk_ok_frame t t' Hl Hs (proj1 mt_blk0)) (proj2 mt_blk0)) as Hbk.
  constructor; unfold RK.ms_fast_inv, RK.ms_slow_inv in *; rewrite ?Hc, ?Hw, ?Hl, ?Hi, ?Hd; assumption.
Qed.
