(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.DMatchIface — group M (deflate matching and window): the pair
    statements other groups use.

                  , group M.  Published on day 1 with every statement
    [Admitted]; each one is replaced by a re-export of its proof (proof files
    under [DMatch/]) as it is proved.  Consumers: group D's dispatch, block
    driver and [deflate_stored] (D12, D8, D7, D13).

    | statement              | pair | S5                       | RT                                 |
    |------------------------|------|--------------------------|------------------------------------|
    | [dm_compress_bound]    | D5   | [compressBound_m]        | [ZRepro.zr_deflate_bound 15]       |
    | [dm_entry]             | D1   | [IProbe.s5_entry]        | [IProbe.rt_entry]                  |
    | [dm_read_buf_window]   | D17  | [read_buf (RB_window o)] | [read_buf] + [win_blit]            |
    | [dm_read_buf_next_out] | D17  | [read_buf RB_next_out]   | [read_buf] + [setZ_out]            |
    | [dm_fill_window]       | D17  | [fill_window]            | [fill_window] (as [fill_if true])  |
    | [dm_deflate_fast]      | D14  | [deflate_fast]           | [deflate_fast]                     |
    | [dm_deflate_slow]      | D15  | [deflate_slow]           | [deflate_slow]                     |
    | [dm_deflate_huff]      | D16  | [deflate_huff]           | [deflate_huff]                     |
    | [dm_deflate_rle]       | D16  | [deflate_rle]            | [deflate_rle]                      |

    The block-state map [bs_of] is [IRelDefl]'s.  Group D's emission
    invariant [em_inv] (S5 side: pending queue empty, room for one more
    symbol), its field view [em_view] and [fb_lz] (RT side: what a flush needs
    of the window) come from [DEmit/DEmitIface.v].  The matching invariant
    [mt_inv] is in [DMatchDefs.v]; it contains group R's [ms_inv] /
    [ms_fast_inv] / [ms_slow_inv] ([Risk/RiskIface.v]).

    Ownership: group M (pc-match).  A change goes through the part C lead. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IProbe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MBasic
  Core.Bridge.DMatch.MReadBuf Core.Bridge.DMatch.MEntry Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* D5: compressBound                                                         *)
(* ------------------------------------------------------------------------- *)

(** S5's [compressBound] is RT's [deflateBound] at windowBits 15 (S5 only adds
    a [wrap64] cast, the identity below 2^60). *)
Theorem dm_compress_bound : forall len, 0 <= len < 2 ^ 60 ->
  ubsan_halts.Z.Deflate.compressBound_m len = ZRepro.zr_deflate_bound 15 len.
Proof. exact MBasic.m_compress_bound. Qed.

(* ------------------------------------------------------------------------- *)
(* D1: the state at the deflate entry, every level and every input           *)
(* ------------------------------------------------------------------------- *)

(** Generalises [IProbe.deflate_entry_related] from one input to all inputs
    compress_fuzzer can pass: S5's state just after [deflate_m] installs the
    call's stream, against RT's [defl_new level 8 15 8 0] with the same call
    installed ([zr_deflate]'s [s1]). *)
Theorem dm_entry : forall level data,
  0 <= level <= 9 -> Forall (fun b => 0 <= b < 256) data -> zlength data <= 1048573 ->
  exists t, IProbe.rt_entry level data = Some t
         /\ dst_rel (IProbe.s5_entry level data) t [] []
         /\ RtDeflate14.defl_wf t /\ mt_inv t.
Proof. exact MEntry.m_entry. Qed.

(** What group D's flush pairs need of the window holds at every point where
    [mt_inv] does. *)
(** What group D's flush pairs need of the window holds at every point where
    [mt_inv_g w m] does. *)
Theorem mt_inv_fb_lz_g : forall w m t, mt_inv_g w m t -> fb_lz t.
Proof. intros w m. exact (m_fb_lz_g w m). Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Theorem mt_inv_fb_lz : forall t, mt_inv t -> fb_lz t.
Proof.
  intros. first [ eapply (mt_inv_fb_lz_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (mt_inv_fb_lz_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* D17: read_buf and fill_window                                             *)
(* ------------------------------------------------------------------------- *)

(** [read_buf] into the window at [off] (fill_window, deflate_stored's tail).
    RT's [read_buf] returns the bytes; its callers blit them at [off].  The
    write must fit S5's window (S5 drops a write past its end). *)
Theorem dm_read_buf_window : forall s t pre_out pre_in off size,
  dst_rel s t pre_out pre_in -> rb_ok t -> 0 <= size -> 0 <= off ->
  off + Z.min size (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) <= RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t) ->
  snd (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size)
    = Chunk.zlen (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
  /\ dst_rel (fst (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size))
       (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
          (RtDeflate14.setD_ls (RtDeflate14.setL_window
                         (RtDeflate14.win_blit (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size
                           (RtDeflate14.d_strm t))) off
                                      (RtDeflate14.ls_window (RtDeflate14.d_ls t)))
                         (RtDeflate14.d_ls t)) t))
       pre_out pre_in
  /\ rb_ok (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t))) t)
  /\ em_view (fst (ubsan_halts.Z.DeflateLz.read_buf s (ubsan_halts.Z.DeflateLz.RB_window off) size)) = em_view s.
Proof.
  intros s t pre_out pre_in off size H1 H2 H3 H4 H5.
  destruct (MReadBuf.m_read_buf_window s t pre_out pre_in off size H1 H2 H3 H4 H5) as (A & B & C).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. apply MReadBuf.m_rb_em_view_window.
Qed.

(** [read_buf] straight to the output (deflate_stored's direct copy).  RT's
    caller appends the bytes to [zs_out]; S5's [read_buf] emits them. *)
Theorem dm_read_buf_next_out : forall s t pre_out pre_in size,
  dst_rel s t pre_out pre_in -> rb_ok t -> 0 <= size ->
  snd (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size)
    = Chunk.zlen (fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
  /\ dst_rel (fst (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size))
       (RtDeflate14.setD_strm (RtDeflate14.setZ_out (RtDeflate14.zs_out (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap
         t) size (RtDeflate14.d_strm t)))
                                   ++ fst (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))
                                  (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t)))) t)
       pre_out pre_in
  /\ rb_ok (RtDeflate14.setD_strm (snd (RtDeflate14.read_buf (RtDeflate14.d_wrap t) size (RtDeflate14.d_strm t))) t)
  /\ em_view (fst (ubsan_halts.Z.DeflateLz.read_buf s ubsan_halts.Z.DeflateLz.RB_next_out size)) = em_view s.
Proof.
  intros s t pre_out pre_in size H1 H2 H3.
  destruct (MReadBuf.m_read_buf_next_out s t pre_out pre_in size H1 H2 H3) as (A & B & C).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. apply MReadBuf.m_rb_em_view_next_out.
Qed.

(** [fill_window], as both block loops call it (lookahead below
    MIN_LOOKAHEAD).  S5 runs 263 trips at most, RT [avail_in + 2]; neither
    bound is reached.  Afterwards the window has room for a full match at
    [strstart]. *)
(** [fill_window], as both block loops call it (lookahead below
    MIN_LOOKAHEAD).  S5 runs 263 trips at most, RT [avail_in + 2]; neither
    bound is reached.  Afterwards the window has room for a full match at
    [strstart]. *)
Theorem dm_fill_window_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  dst_rel (ubsan_halts.Z.DeflateLz.fill_window s) (RtDeflate14.fill_if true t) pre_out pre_in
  /\ mt_inv_g w m (RtDeflate14.fill_if true t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.fill_if true t)) + 262 <= (2 * 2 ^ w)
  /\ em_view (ubsan_halts.Z.DeflateLz.fill_window s) = em_view s.
Proof. intros w m. exact (m_fill_window_g w m). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_fill_window : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) < 262 ->
  dst_rel (ubsan_halts.Z.DeflateLz.fill_window s) (RtDeflate14.fill_if true t) pre_out pre_in
  /\ mt_inv (RtDeflate14.fill_if true t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls (RtDeflate14.fill_if true t)) + 262 <= 65536
  /\ em_view (ubsan_halts.Z.DeflateLz.fill_window s) = em_view s.
Proof.
  intros s t pre_out pre_in Hd Hm Hla.
  destruct (dm_fill_window_g 15 8 s t pre_out pre_in Hd (mt_inv_to_g t Hm) Hla) as (A & B & C & D).
  (* mt_inv back: fill_if keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv (RtDeflate14.fill_if true t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg (RtDeflate14.fill_if true t)) = RtDeflate14.d_wrap
      (RtDeflate14.fill_if true t))
      by (rewrite (mtg_cfg _ _ _ B) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, RtParamsFacts.cf_fill, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|]. split; [|exact D].
  change 65536 with (2 * 2 ^ 15). exact C.
Qed.

(* ------------------------------------------------------------------------- *)
(* D14, D15: deflate_fast and deflate_slow                                   *)
(* ------------------------------------------------------------------------- *)

(** One [deflate_fast] call (levels 1-3), from any related state with the
    matching invariant and group D's emission invariant.  The block states
    agree, the states stay related, and the emission invariant is back
    whenever output room is left (every exit that is not a full output
    buffer). *)
(** One [deflate_fast] call (levels 1-3), from any related state with the
    matching invariant and group D's emission invariant.  The block states
    agree, the states stay related, and the emission invariant is back
    whenever output room is left (every exit that is not a full output
    buffer). *)
Theorem dm_deflate_fast_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) = fst (RtDeflate14.deflate_fast flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) (snd (RtDeflate14.deflate_fast flush t)) pre_out
    pre_in
  /\ mt_inv_g w m (snd (RtDeflate14.deflate_fast flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))).
Proof. intros w m EP. exact (m_deflate_fast_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_fast : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) = fst (RtDeflate14.deflate_fast flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) (snd (RtDeflate14.deflate_fast flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_fast flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (dm_deflate_fast_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_fast flush t)) in *.
  (* mt_inv back: deflate_fast keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_fast, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(** One [deflate_slow] call (levels 4-9), same shape.  NOTE: the [dst_rel]
    conclusion needs [lz_rel]'s prev_match conjunct read mod 2^32, like
    match_start (done by the lead in           ): deflate_slow copies
    match_start into prev_match on every trip, and RT's match_start is
    negative after a window slide when the last hit is older than w_size. *)
(** One [deflate_slow] call (levels 4-9), same shape.  NOTE: the [dst_rel]
    conclusion needs [lz_rel]'s prev_match conjunct read mod 2^32, like
    match_start (done by the lead in           ): deflate_slow copies
    match_start into prev_match on every trip, and RT's match_start is
    negative after a window slide when the last hit is older than w_size. *)
Theorem dm_deflate_slow_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) = fst (RtDeflate14.deflate_slow flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) (snd (RtDeflate14.deflate_slow flush t)) pre_out
    pre_in
  /\ mt_inv_g w m (snd (RtDeflate14.deflate_slow flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))).
Proof. intros w m EP. exact (m_deflate_slow_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_slow : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) = fst (RtDeflate14.deflate_slow flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) (snd (RtDeflate14.deflate_slow flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_slow flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (dm_deflate_slow_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_slow flush t)) in *.
  (* mt_inv back: deflate_slow keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_slow, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* D16: deflate_huff and deflate_rle (J2,             ,           )          *)
(* ------------------------------------------------------------------------- *)

(** One [deflate_huff] call (strategy Z_HUFFMAN_ONLY, any level 1-9), same shape as D14 / D15. *)
(** One [deflate_huff] call (strategy Z_HUFFMAN_ONLY, any level 1-9), same shape as D14 / D15. *)
Theorem dm_deflate_huff_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) = fst (RtDeflate14.deflate_huff flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) (snd (RtDeflate14.deflate_huff flush t)) pre_out
    pre_in
  /\ mt_inv_g w m (snd (RtDeflate14.deflate_huff flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))).
Proof. intros w m EP. exact (m_deflate_huff_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_huff : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) = fst (RtDeflate14.deflate_huff flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)) (snd (RtDeflate14.deflate_huff flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_huff flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (dm_deflate_huff_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_huff flush t)) in *.
  (* mt_inv back: deflate_huff keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_huff, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(** One [deflate_rle] call (strategy Z_RLE, any level 1-9), same shape. *)
(** One [deflate_rle] call (strategy Z_RLE, any level 1-9), same shape. *)
Theorem dm_deflate_rle_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_rle s flush)) = fst (RtDeflate14.deflate_rle flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_rle s flush)) (snd (RtDeflate14.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RtDeflate14.deflate_rle flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_rle s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_rle s flush))).
Proof. intros w m EP. exact (m_deflate_rle_g w m EP). Qed.
(** [lbs_auto]: the [lb <= lit_bufsize s] premise of a group-D pair call ([DEmitIfaceG.em_pairs_w (2 ^ (m + 6))]),
    from a [dst_rel s t _ _] and an [mt_inv_g w m p] whose configuration is [t]'s up to conversion. *)
Ltac cfg_for w m t :=
  first [ match goal with Hm : mt_inv_g w m ?p |- _ => exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : rt_frame ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ F); exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : emit_facts ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ (ef_frame _ _ F)); exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : trip_facts ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ (tf_frame _ _ F)); exact ((m_cfg_facts_g w m) p Hm) end ].
Ltac lbs_auto :=
  match goal with |- _ <= ubsan_halts.Z.DeflateState.ds_lit_bufsize ?s =>
    match goal with H : dst_rel s ?t _ _ |- _ =>
      match goal with Hm : mt_inv_g ?w ?m _ |- _ =>
        rewrite (lbs_of_dst_g w m _ _ _ _ H ltac:(cfg_for w m t)); lia
      end
    end
  end.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_rle : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_rle s flush)) = fst (RtDeflate14.deflate_rle flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_rle s flush)) (snd (RtDeflate14.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_rle flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_rle s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_rle s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (dm_deflate_rle_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_rle flush t)) in *.
  (* mt_inv back: deflate_rle keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_rle, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.
