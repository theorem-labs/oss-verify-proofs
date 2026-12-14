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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import MLz MFast1 MFast4 MLazy3 DMatchDefsG MChainW MFill2 MFill3 MFill4 MFast7 MLazy6 MHuff MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require IProbe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Export DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MBasic MReadBuf MEntry MLz MFill4 MFast7 MLazy6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MHuff MRle.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SLz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz expanded *)
(* kitfix4 alias stage: Module SBlk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk expanded *)
Module SDfl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.

(* ------------------------------------------------------------------------- *)
(* D5: compressBound                                                         *)
(* ------------------------------------------------------------------------- *)

(** S5's [compressBound] is RT's [deflateBound] at windowBits 15 (S5 only adds
    a [wrap64] cast, the identity below 2^60). *)
Theorem dm_compress_bound : forall len, 0 <= len < 2 ^ 60 ->
  SDfl.compressBound_m len = ZRepro.zr_deflate_bound 15 len.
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
         /\ RD.defl_wf t /\ mt_inv t.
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
  off + Z.min size (Chunk.zlen (RD.zs_in (RD.d_strm t))) <= RD.ls_windowsize (RD.d_ls t) ->
  snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_window off) size)
    = Chunk.zlen (fst (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_window off) size))
       (RD.setD_strm (snd (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))
          (RD.setD_ls (RD.setL_window
                         (RD.win_blit (fst (RD.read_buf (RD.d_wrap t) size (RD.d_strm t))) off
                                      (RD.ls_window (RD.d_ls t)))
                         (RD.d_ls t)) t))
       pre_out pre_in
  /\ rb_ok (RD.setD_strm (snd (RD.read_buf (RD.d_wrap t) size (RD.d_strm t))) t)
  /\ em_view (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_window off) size)) = em_view s.
Proof.
  intros s t pre_out pre_in off size H1 H2 H3 H4 H5.
  destruct (MReadBuf.m_read_buf_window s t pre_out pre_in off size H1 H2 H3 H4 H5) as (A & B & C).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. apply MReadBuf.m_rb_em_view_window.
Qed.

(** [read_buf] straight to the output (deflate_stored's direct copy).  RT's
    caller appends the bytes to [zs_out]; S5's [read_buf] emits them. *)
Theorem dm_read_buf_next_out : forall s t pre_out pre_in size,
  dst_rel s t pre_out pre_in -> rb_ok t -> 0 <= size ->
  snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_next_out size)
    = Chunk.zlen (fst (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_next_out size))
       (RD.setD_strm (RD.setZ_out (RD.zs_out (snd (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))
                                   ++ fst (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))
                                  (snd (RD.read_buf (RD.d_wrap t) size (RD.d_strm t)))) t)
       pre_out pre_in
  /\ rb_ok (RD.setD_strm (snd (RD.read_buf (RD.d_wrap t) size (RD.d_strm t))) t)
  /\ em_view (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.read_buf s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.RB_next_out size)) = em_view s.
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
  RD.ls_lookahead (RD.d_ls t) < 262 ->
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s) (RD.fill_if true t) pre_out pre_in
  /\ mt_inv_g w m (RD.fill_if true t)
  /\ RD.ls_strstart (RD.d_ls (RD.fill_if true t)) + 262 <= (2 * 2 ^ w)
  /\ em_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s) = em_view s.
Proof. intros w m. exact (m_fill_window_g w m). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_fill_window : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t ->
  RD.ls_lookahead (RD.d_ls t) < 262 ->
  dst_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s) (RD.fill_if true t) pre_out pre_in
  /\ mt_inv (RD.fill_if true t)
  /\ RD.ls_strstart (RD.d_ls (RD.fill_if true t)) + 262 <= 65536
  /\ em_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s) = em_view s.
Proof.
  intros s t pre_out pre_in Hd Hm Hla.
  destruct (dm_fill_window_g 15 8 s t pre_out pre_in Hd (mt_inv_to_g t Hm) Hla) as (A & B & C & D).
  (* mt_inv back: fill_if keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv (RD.fill_if true t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    assert (Wu : RC.dg_wrap (RD.d_cfg (RD.fill_if true t)) = RD.d_wrap (RD.fill_if true t))
      by (rewrite (mtg_cfg _ _ _ B) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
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
  1 <= RC.dg_level (RD.d_cfg t) <= 3 ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush)) = fst (RD.deflate_fast flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush)) (snd (RD.deflate_fast flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RD.deflate_fast flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv_w (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush))).
Proof. intros w m EP. exact (m_deflate_fast_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_fast : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  1 <= RC.dg_level (RD.d_cfg t) <= 3 ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush)) = fst (RD.deflate_fast flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush)) (snd (RD.deflate_fast flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_fast flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_fast s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (dm_deflate_fast_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RD.deflate_fast flush t)) in *.
  (* mt_inv back: deflate_fast keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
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
  4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush)) = fst (RD.deflate_slow flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush)) (snd (RD.deflate_slow flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RD.deflate_slow flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv_w (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush))).
Proof. intros w m EP. exact (m_deflate_slow_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_slow : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush)) = fst (RD.deflate_slow flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush)) (snd (RD.deflate_slow flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_slow flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_slow s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (dm_deflate_slow_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RD.deflate_slow flush t)) in *.
  (* mt_inv back: deflate_slow keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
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
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush)) = fst (RD.deflate_huff flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush)) (snd (RD.deflate_huff flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RD.deflate_huff flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv_w (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush))).
Proof. intros w m EP. exact (m_deflate_huff_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_huff : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush)) = fst (RD.deflate_huff flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush)) (snd (RD.deflate_huff flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_huff flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush))) <> 0 ->
      em_inv (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_huff s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (dm_deflate_huff_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RD.deflate_huff flush t)) in *.
  (* mt_inv back: deflate_huff keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_huff, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(** One [deflate_rle] call (strategy Z_RLE, any level 1-9), same shape. *)
(** One [deflate_rle] call (strategy Z_RLE, any level 1-9), same shape. *)
Theorem dm_deflate_rle_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush)) = fst (RD.deflate_rle flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush)) (snd (RD.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RD.deflate_rle flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush))) <> 0 ->
      em_inv_w (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush))).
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
  match goal with |- _ <= DS.ds_lit_bufsize ?s =>
    match goal with H : dst_rel s ?t _ _ |- _ =>
      match goal with Hm : mt_inv_g ?w ?m _ |- _ =>
        rewrite (lbs_of_dst_g w m _ _ _ _ H ltac:(cfg_for w m t)); lia
      end
    end
  end.
(* Corollary of the general lemma above. *)
Theorem dm_deflate_rle : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush)) = fst (RD.deflate_rle flush t)
  /\ dst_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush)) (snd (RD.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_rle flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush))) <> 0 ->
      em_inv (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.deflate_rle s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (dm_deflate_rle_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RD.deflate_rle flush t)) in *.
  (* mt_inv back: deflate_rle keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_rle, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.
