(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast1 — group M: what both block loops (D14, D15) share.

    - [rt_fb_frame], [rt_fbo_frame]: RT's flushes touch only the trees, the
      output side of the stream, and [block_start := strstart].
    - [m_fill_measure]: RT's [fill_window] moves bytes from the unread input
      to the lookahead, so [zlen zs_in + lookahead] is unchanged (the loop
      measure of both [deflate_fast] and [deflate_slow]).
    - [mt_inv_trip]: [mt_inv] after a trip, from group R's invariants and
      the window facts a trip keeps.
    - [s5_early] / [m_early]: the top-of-trip fill and its two early exits,
      identical in [deflate_fast_body] and [deflate_slow_body], against RT's
      [ds_need] / [ds_fill] tests in [df_step] and [ds_step]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MReadBuf Core.Bridge.DMatch.MFill1
  Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT's flushes                                                          *)
(* ------------------------------------------------------------------------- *)

Record rt_frame (t t' : RtDeflate14.DSt) : Prop := mkRtFrame {
  rf_cfg  : RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t;
  rf_wrap : RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t;
  rf_in   : RtDeflate14.zs_in (RtDeflate14.d_strm t') = RtDeflate14.zs_in (RtDeflate14.d_strm t);
  rf_done : RtDeflate14.zs_done (RtDeflate14.d_strm t') = RtDeflate14.zs_done (RtDeflate14.d_strm t);
  rf_tin  : RtDeflate14.zs_totalin (RtDeflate14.d_strm t') = RtDeflate14.zs_totalin (RtDeflate14.d_strm t)
}.

Lemma rt_flush_pending_frame : forall s,
  rt_frame s (RtDeflate14.flush_pending s) /\ RtDeflate14.d_ls (RtDeflate14.flush_pending s) = RtDeflate14.d_ls s.
Proof.
  intros s. unfold RtDeflate14.flush_pending. cbv zeta.
  destruct (Z.eqb _ 0); (split; [constructor|]); reflexivity.
Qed.

Lemma rt_fbo_frame : forall last s,
  rt_frame s (RtDeflate14.flush_block_only last s)
  /\ RtDeflate14.d_ls (RtDeflate14.flush_block_only last s)
     = RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls s)) (RtDeflate14.d_ls s).
Proof.
  intros last s. unfold RtDeflate14.flush_block_only. cbv zeta.
  match goal with |- context [RtDeflate14.flush_pending ?x] => destruct (rt_flush_pending_frame x) as [[F1 F2 F3 F4 F5]
    F6] end.
  rewrite F6. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setD_ts RtDeflate14.setD_strm] in *.
  split; [constructor|reflexivity].
  - rewrite F1. reflexivity.
  - rewrite F2. reflexivity.
  - rewrite F3. reflexivity.
  - rewrite F4. reflexivity.
  - rewrite F5. reflexivity.
Qed.

Lemma rt_fb_frame : forall last s,
  rt_frame s (snd (RtDeflate14.flush_block last s))
  /\ RtDeflate14.d_ls (snd (RtDeflate14.flush_block last s))
     = RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls s)) (RtDeflate14.d_ls s).
Proof.
  intros last s. unfold RtDeflate14.flush_block. cbv zeta.   (* [fb14] the twin's three-way answer *)
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply rt_fbo_frame.
Qed.

(** [fb14] the same at RT's own FLUSH_BLOCK (RT's loops call it at 0) *)
Lemma rt_fb_frame131 : forall last s,
  rt_frame s (snd (PngModel.Deflate.flush_block last s))
  /\ RtDeflate14.d_ls (snd (PngModel.Deflate.flush_block last s))
     = RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls s)) (RtDeflate14.d_ls s).
Proof.
  intros last s. unfold PngModel.Deflate.flush_block. destruct (Z.eqb _ 0); apply rt_fbo_frame.
Qed.

(** B4: a flush leaves no symbol ([_tr_flush_block] ends in [init_block]). *)
Lemma tr_flush_block_symnext : forall buf sl last lv st dt s,
  PngModel.Trees.ts_symnext (snd (PngModel.Trees.tr_flush_block buf sl last lv st dt s)) = 0.
Proof.
  intros buf sl last lv st dt s. unfold PngModel.Trees.tr_flush_block.
  destruct (Z.ltb 0 lv); destruct (Z.eqb last 0); reflexivity.
Qed.

Lemma rt_fbo_symnext : forall last s, PngModel.Trees.ts_symnext (RtDeflate14.d_ts (RtDeflate14.flush_block_only last s))
  = 0.
Proof.
  intros last s. unfold RtDeflate14.flush_block_only. cbv zeta. rewrite flush_pending_symnext.
  cbn [RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_ts RtDeflate14.setD_strm]. apply tr_flush_block_symnext.
Qed.

Lemma rt_fb_symnext : forall last s, PngModel.Trees.ts_symnext (RtDeflate14.d_ts (snd (RtDeflate14.flush_block last s)))
  = 0.
Proof.
  intros last s.
  assert (E : snd (RtDeflate14.flush_block last s) = RtDeflate14.flush_block_only last s)
    by (unfold RtDeflate14.flush_block; cbv zeta; repeat match goal with |- context [if ?c then _ else _] => destruct c
      end;
        reflexivity).   (* [fb14] *)
  rewrite E. apply rt_fbo_symnext.
Qed.

(** [fb14] the same at RT's own FLUSH_BLOCK *)
Lemma rt_fb_symnext131 : forall last s, PngModel.Trees.ts_symnext (RtDeflate14.d_ts (snd (PngModel.Deflate.flush_block
  last s))) = 0.
Proof.
  intros last s.
  assert (E : snd (PngModel.Deflate.flush_block last s) = RtDeflate14.flush_block_only last s)
    by (unfold PngModel.Deflate.flush_block; destruct (Z.eqb _ 0); reflexivity).
  rewrite E. apply rt_fbo_symnext.
Qed.

(** B4: each tally takes one symbol-buffer entry (3 bytes). *)
Lemma tally_dist_symnext : forall d l se ts,
  PngModel.Trees.ts_symnext (snd (PngModel.Trees.tr_tally_dist d l se ts)) = PngModel.Trees.ts_symnext ts + 3.
Proof. intros. reflexivity. Qed.
Lemma tally_lit_symnext : forall c se ts,
  PngModel.Trees.ts_symnext (snd (PngModel.Trees.tr_tally_lit c se ts)) = PngModel.Trees.ts_symnext ts + 3.
Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The loop measure across a fill                                        *)
(* ------------------------------------------------------------------------- *)

Lemma rt_fw_insert_la : forall f g str l, RtDeflate14.ls_lookahead (RtDeflate14.fw_insert f g str l) =
  RtDeflate14.ls_lookahead l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [RtDeflate14.fw_insert]; [reflexivity|].
  destruct (Z.eqb (RtDeflate14.ls_insert l) 0); [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [rt_ls; reflexivity|].
  rewrite IH. rt_ls. reflexivity.
Qed.

Lemma rt_fw_seed_la : forall g l, RtDeflate14.ls_lookahead (RtDeflate14.fw_seed g l) = RtDeflate14.ls_lookahead l.
Proof.
  intros g l. unfold RtDeflate14.fw_seed. destruct (Z.leb _ _); [|reflexivity]. cbv zeta.
  rewrite rt_fw_insert_la. rt_ls. reflexivity.
Qed.

Lemma rt_fw_loop_measure_g : forall w n g wrap l st,
  Chunk.dg_w_size g = (2 ^ w) ->
  Chunk.zlen (RtDeflate14.zs_in (snd (RtDeflate14.fw_loop n g wrap l st))) + RtDeflate14.ls_lookahead (fst
    (RtDeflate14.fw_loop n g wrap l st))
  = Chunk.zlen (RtDeflate14.zs_in st) + RtDeflate14.ls_lookahead l.
Proof.
  induction n as [|n IH]; intros g wrap l st Hw; [reflexivity|].
  cbn [RtDeflate14.fw_loop]. rewrite m_rt_body_shape.
  assert (Hm : 0 <= snd (rt_pre g l)).
  { unfold rt_pre. cbv zeta. rewrite Hw.
    assert (0 <= Base.u32 (RtDeflate14.ls_windowsize l - RtDeflate14.ls_lookahead l - RtDeflate14.ls_strstart l))
      by (unfold Base.u32; apply Z.mod_pos_bound; lia).
    destruct (Z.leb _ _); cbn [snd]; lia. }
  assert (Hla : RtDeflate14.ls_lookahead (fst (rt_pre g l)) = RtDeflate14.ls_lookahead l).
  { unfold rt_pre. cbv zeta. destruct (Z.leb _ _); cbn [fst]; [|reflexivity].
    unfold rt_slide, RtDeflate14.slide_hash. cbv zeta.
    match goal with |- context [if ?c then _ else _] => destruct c end; rt_ls; reflexivity. }
  destruct (m_rt_rb_lens wrap (snd (rt_pre g l)) st Hm) as (K1 & K2 & _ & _).
  destruct (Z.eqb (Chunk.zlen (RtDeflate14.zs_in st)) 0); cbn [fst snd]; [rewrite Hla; reflexivity|].
  set (st' := snd (RtDeflate14.read_buf wrap (snd (rt_pre g l)) st)) in *.
  set (l' := RtDeflate14.fw_seed g (rt_blit (fst (RtDeflate14.read_buf wrap (snd (rt_pre g l)) st)) (fst (rt_pre g
    l)))).
  assert (Hl' : RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l + Chunk.zlen (fst (RtDeflate14.read_buf wrap
    (snd (rt_pre g l)) st))).
  { subst l'. rewrite rt_fw_seed_la. unfold rt_blit. rt_ls. rewrite Hla. reflexivity. }
  destruct (Z.ltb (RtDeflate14.ls_lookahead l') Chunk.MIN_LOOKAHEAD && negb (Z.eqb (Chunk.zlen (RtDeflate14.zs_in st'))
    0));
    [rewrite IH by exact Hw|cbn [fst snd]]; lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_fw_loop_measure : forall n g wrap l st,
  Chunk.dg_w_size g = 32768 ->
  Chunk.zlen (RtDeflate14.zs_in (snd (RtDeflate14.fw_loop n g wrap l st))) + RtDeflate14.ls_lookahead (fst
    (RtDeflate14.fw_loop n g wrap l st))
  = Chunk.zlen (RtDeflate14.zs_in st) + RtDeflate14.ls_lookahead l.
Proof.
  intros. first [ eapply (rt_fw_loop_measure_g 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_fw_loop_measure_g 15); via_g_close ].
Qed.

Lemma rt_hw_la : forall l, RtDeflate14.ls_lookahead (RtDeflate14.fw_highwater l) = RtDeflate14.ls_lookahead l.
Proof.
  intros l. unfold RtDeflate14.fw_highwater. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; rt_ls; reflexivity.
Qed.

Lemma m_fill_measure_g : forall w t, Chunk.dg_w_size (RtDeflate14.d_cfg t) = (2 ^ w) ->
  Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm (RtDeflate14.fill_if true t))) + RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls (RtDeflate14.fill_if true t))
  = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t).
Proof.
  intros w t Hw. unfold RtDeflate14.fill_if, RtDeflate14.fill_window. cbv zeta. cbn [RtDeflate14.d_ls RtDeflate14.d_strm
    RtDeflate14.setD_ls RtDeflate14.setD_strm fst snd].
  rewrite rt_hw_la. apply (rt_fw_loop_measure_g w). exact Hw.
Qed.
Lemma m_fill_measure : forall t, Chunk.dg_w_size (RtDeflate14.d_cfg t) = 32768 ->
  Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm (RtDeflate14.fill_if true t))) + RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls (RtDeflate14.fill_if true t))
  = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t).
Proof.
  intros. first [ eapply (m_fill_measure_g 15); via_g_close
    | apply s5_geom_of_g; eapply (m_fill_measure_g 15); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  mt_inv after a trip                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma mt_inv_trip_g : forall w m p t',
  mt_inv_g w m p -> RiskIface.ms_inv t' ->
  (Chunk.dg_level (RtDeflate14.d_cfg t') <= 3 -> RiskIface.ms_fast_inv t') ->
  (4 <= Chunk.dg_level (RtDeflate14.d_cfg t') -> RiskIface.ms_slow_inv t') ->
  rt_frame p t' ->
  RtDeflate14.ls_window (RtDeflate14.d_ls t') = RtDeflate14.ls_window (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_highwater (RtDeflate14.d_ls t') = RtDeflate14.ls_highwater (RtDeflate14.d_ls p) ->
  (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 0
   \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t'))) ->
  0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') <= 258 -> 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') <= 258
    ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t')
    = RtDeflate14.ls_strstart (RtDeflate14.d_ls p) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t') ->
  (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p)
   \/ RtDeflate14.ls_strstart (RtDeflate14.d_ls p) <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') <=
     RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  (* J2-G2 batch: match_start only while a match is pending ([(mtg_slid _ _)]'s guard): it is p's, whose match was
     pending too, or a position at or below strstart *)
  (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') ->
   (RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') = RtDeflate14.ls_matchstart (RtDeflate14.d_ls p) /\ Chunk.MIN_MATCH
     <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls p))
   \/ 0 <= RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') -> 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
    t')) ->
  (* B4: the block's reach after the trip (the caller's, from the trip's tallies and flush: blk_ok_trip,
     blk_ok_flushed below) *)
  blk_ok t' ->
  mt_inv_g w m t'.
Proof.
  intros w m p t' Hp Hms Hfa Hsl [F1 F2 F3 F4 F5] Hwin Hhw Hma Hml Hpl Hsum Hss Hbs Hmst Hpend Hblk.
  pose proof (RiskIface.mi_str _ Hms) as Hstr. pose proof (RiskIface.mi_look _ Hms) as Hlk.
  pose proof (RiskIface.mi_str _ ((mtg_ms _ _) p Hp)) as Hstr0.
  destruct Hp as [Hgeo Hlev Hcfg Hwr Hrb Hms0 Hfa0 Hsl0 Hwin0 Hma0 Hml0 Hbs0 Hhw0 Hslid Hinl Hpend0 Hstrat0].
  destruct Hslid as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
  constructor.
  - exact Hgeo.
  - rewrite F1; exact Hlev.
  - rewrite F1, F2; exact Hcfg.   (* J2-G2: (mtg_cfg _ _) reads the wrap *)
  - rewrite F2; exact Hwr.
  - unfold rb_ok in *; rewrite F2, F3, F5; exact Hrb.
  - exact Hms.
  - exact Hfa.
  - exact Hsl.
  - rewrite Hwin; exact Hwin0.
  - exact Hma.
  - split; assumption.
  - destruct Hbs as [E|E]; [rewrite E|]; lia.
  - rewrite Hhw; exact Hhw0.
  - exists slid. rewrite F4.
    split; [lia|]. split; [lia|]. split; [destruct Hbs as [E|E]; rewrite ?E; lia|].
    split; intros Hq; destruct (Hmst Hq) as [[E' Hq0]|E']; rewrite ?E'; [specialize (Z3 Hq0); lia | lia
                                                                       | specialize (Z4 Hq0); lia | lia].
  - (* the block's reach is the caller's; the call's input is untouched by a trip (rt_frame) *)
    split; [exact Hblk | rewrite F3; exact (proj2 Hinl)].
  - exact Hpend.
  - rewrite F1; exact Hstrat0.   (* J2-S1: (mtg_strat _ _) *)
Qed.

(** B4: the block's reach after a trip with no flush, from [p]'s: the block start stays, and the [strstart]
    advance is paid by the symbols the trip tallied (86 per symbol-buffer slot, 258 per symbol) and the
    pending-match flag (S5's [xr_ext] step). *)
Lemma blk_ok_trip : forall w m p t',
  mt_inv_g w m p ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls p) ->
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') <= 3 * 2 ^ 15 ->
  RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') - RtDeflate14.ls_strstart (RtDeflate14.d_ls p) +
    RtDeflate14.ls_matchavail (RtDeflate14.d_ls p)
    <= 86 * (PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') - PngModel.Trees.ts_symnext (RtDeflate14.d_ts p)) +
      RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') ->
  blk_ok t'.
Proof.
  intros w m p t' Hp Ws Sb Bs Adv.
  apply (blk_ok_step p t' Sb); [lia | exact (proj1 ((mtg_blk _ _) p Hp))].
Qed.

(** B4: RT's symbol count is S5's ([sym_rel]), within S5's [sym_end] ([geom_rel]), which the geometry puts at
    [3 * (2^(m+6) - 1)]: below [3 * 2^15] at every memory level. *)
Lemma symnext_of_rel : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) <= 3 * 2 ^ 15.
Proof.
  intros w m s t po pi ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Se & _) & _ & _ & (Sn & Sr & _) & _) Hc.
  pose proof ((cfg_sym_end _ _) _ Hc) as Ce. pose proof (cfg_geom _ _ _ Hc) as [_ Hm9].
  assert (P : 2 ^ (m + 6) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in *. lia.
Qed.

Lemma symnext_of_rel_fr : forall w m p0 s t po pi, mt_inv_g w m p0 -> rt_frame p0 t -> dst_rel s t po pi ->
  0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) <= 3 * 2 ^ 15.
Proof.
  intros w m p0 s t po pi Hm Fr Hd. apply (symnext_of_rel w m s t po pi Hd).
  rewrite (rf_cfg _ _ Fr). exact ((m_cfg_facts_g w m) p0 Hm).
Qed.

(* B4: blk_ok_flushed (right after a flush) lives in DMatchDefs, beside the field. *)
(** The old [mt_inv] back from the [15] / [8] instance across an RT frame (the frame keeps [d_wrap]). *)
Lemma mt_inv_of_g_frame : forall p t, mt_inv p -> rt_frame p t -> mt_inv_g 15 8 t -> mt_inv t.
Proof.
  intros p t Hp Fr G. apply (proj2 (mt_inv_g_15_8 t)). split; [exact G|].
  destruct Fr as [F1 F2 F3 F4 F5]. rewrite F2. exact (mt_wrap _ Hp).
Qed.
Lemma mt_inv_trip : forall p t',
  mt_inv p -> RiskIface.ms_inv t' ->
  (Chunk.dg_level (RtDeflate14.d_cfg t') <= 3 -> RiskIface.ms_fast_inv t') ->
  (4 <= Chunk.dg_level (RtDeflate14.d_cfg t') -> RiskIface.ms_slow_inv t') ->
  rt_frame p t' ->
  RtDeflate14.ls_window (RtDeflate14.d_ls t') = RtDeflate14.ls_window (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_highwater (RtDeflate14.d_ls t') = RtDeflate14.ls_highwater (RtDeflate14.d_ls p) ->
  (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 0
   \/ (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 1 /\ 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t'))) ->
  0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') <= 258 -> 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') <= 258
    ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t')
    = RtDeflate14.ls_strstart (RtDeflate14.d_ls p) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls p) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t') ->
  (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls p)
   \/ RtDeflate14.ls_strstart (RtDeflate14.d_ls p) <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') <=
     RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  (* J2-G2 batch: match_start only while a match is pending ([mt_slid]'s guard): it is p's, whose match was
     pending too, or a position at or below strstart *)
  (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') ->
   (RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') = RtDeflate14.ls_matchstart (RtDeflate14.d_ls p) /\ Chunk.MIN_MATCH
     <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls p))
   \/ 0 <= RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  (Chunk.MIN_MATCH <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') -> 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
    t')) ->
  blk_ok t' ->
  mt_inv t'.
Proof.
  intros p t' Hp Hms Hfa Hsl Hfr Hwin Hhw Hma Hml Hpl Hsum Hss Hbs Hmst Hpend Hblk.
  apply (proj2 (mt_inv_g_15_8 _)). split.
  - exact (mt_inv_trip_g 15 8 p t' (mt_inv_to_g p Hp) Hms Hfa Hsl Hfr Hwin Hhw Hma Hml Hpl Hsum Hss Hbs Hmst
             Hpend Hblk).
  - destruct Hfr as [F1 F2 F3 F4 F5]. rewrite F2. exact (mt_wrap _ Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The top-of-trip fill                                                  *)
(* ------------------------------------------------------------------------- *)

Definition s5_early (s : ubsan_halts.Z.DeflateState.deflate_state) (flush : Z) :
  ubsan_halts.Z.DeflateState.deflate_state * option ubsan_halts.Z.DeflateBlk.loop_out :=
  if Z.ltb (ubsan_halts.Z.DeflateState.ds_lookahead s) ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD then
    let s := ubsan_halts.Z.DeflateLz.fill_window s in
    if Z.ltb (ubsan_halts.Z.DeflateState.ds_lookahead s) ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD && Z.eqb flush
      Z_NO_FLUSH
    then (s, Some (ubsan_halts.Z.DeflateBlk.LRet ubsan_halts.Z.DeflateLz.need_more))
    else if Z.eqb (ubsan_halts.Z.DeflateState.ds_lookahead s) 0 then (s, Some ubsan_halts.Z.DeflateBlk.LBreak)
    else (s, None)
  else (s, None).

Theorem m_early_g : forall w m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g w m t -> em_inv_w s ->
  let e := s5_early s flush in
  let p0 := RtDeflate14.ds_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv_g w m p0 /\ em_inv_w (fst e)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= (2 * 2 ^ w)
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ match snd e with
     | Some (ubsan_halts.Z.DeflateBlk.LRet b) =>
         b = ubsan_halts.Z.DeflateLz.need_more /\ (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) =
           true
     | Some ubsan_halts.Z.DeflateBlk.LBreak =>
         (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) = false
         /\ (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) 0) = true
     | Some ubsan_halts.Z.DeflateBlk.LCont => False
     | None =>
         (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) = false
         /\ (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) 0) = false
         /\ 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     end.
Proof.
  intros w m s t po pi flush Hd Hm He e p0.
  pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) Hd))) as Ela.
  pose proof ((m_cfg_facts_g w m) t Hm) as Hc.
  subst e p0. unfold s5_early, RtDeflate14.ds_fill, RtDeflate14.ds_need.
  change ubsan_halts.Z.DeflateState.MIN_LOOKAHEAD with 262. change Chunk.MIN_LOOKAHEAD with 262. change Z_NO_FLUSH with
    0.
  rewrite Ela.
  destruct (Z.ltb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)) 262) as [Lt|Ge]; cbn [andb fst snd].
  - destruct ((m_fill_window_g w m) s t po pi Hd Hm Lt) as (F1 & F2 & F3 & F4).
    pose proof ((m_fill_measure_g w) t ((cfg_w_size _ _) _ Hc)) as Fm.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) F1))) as Ela'.
    rewrite Ela'.
    assert (He' : em_inv_w (ubsan_halts.Z.DeflateLz.fill_window s)) by (exact (em_inv_w_frame s _ F4 He)).
    pose proof ((fi_la_g w m) _ ((m_fw_inv_of_mt_g w m) _ F2)) as Hla0.
    destruct (Z.ltb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.fill_if true t))) 262) as [Lt'|Ge'];
      destruct (Z.eqb_spec flush 0) as [Fz|Fz]; cbn [andb];
      [ | destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.fill_if true t))) 0) as [L0|L0]
          ];
      cbn [fst snd andb];
      (split; [exact F1|]); (split; [exact F2|]); (split; [exact He'|]); (split; [exact F3|]);
      (split; [exact Fm|]);
      first [ split; reflexivity | split; [reflexivity|]; split; [reflexivity|]; lia | lia ].
  - change (RtDeflate14.fill_if false t) with t. pose proof ((m_fw_inv_of_mt_g w m) t Hm) as Hf.
    split; [exact Hd|]. split; [exact Hm|]. split; [exact He|].
    split; [pose proof ((fi_room_g w m) t Hf); lia|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.
Theorem m_early : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let e := s5_early s flush in
  let p0 := RtDeflate14.ds_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv p0 /\ em_inv (fst e)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= 65536
  /\ Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ match snd e with
     | Some (ubsan_halts.Z.DeflateBlk.LRet b) =>
         b = ubsan_halts.Z.DeflateLz.need_more /\ (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) =
           true
     | Some ubsan_halts.Z.DeflateBlk.LBreak =>
         (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) = false
         /\ (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) 0) = true
     | Some ubsan_halts.Z.DeflateBlk.LCont => False
     | None =>
         (RtDeflate14.ds_need t && RtDeflate14.ds_need p0 && Z.eqb flush 0) = false
         /\ (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)) 0) = false
         /\ 1 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0)
     end.
Proof.
  intros s t po pi flush Hd Hm He e p0.
  pose proof (m_s5_geom s t (proj1 Hd) Hm) as Hg.
  destruct (m_early_g 15 8 s t po pi flush Hd (mt_inv_to_g t Hm) (em_inv_w_of s He))
    as (A1 & A2 & A3 & A4 & A5 & A6).
  assert (Hw0 : RtDeflate14.d_wrap p0 = 1 \/ RtDeflate14.d_wrap p0 = 2)
    by (subst p0; unfold RtDeflate14.ds_fill; destruct (RtDeflate14.ds_need t); exact (mt_wrap _ Hm)).
  assert (Hm0 : mt_inv p0) by exact (proj2 (mt_inv_g_15_8 _) (conj A2 Hw0)).
  split; [exact A1|]. split; [exact Hm0|].
  split; [apply em_inv_of_w; [pose proof (sg_lit_bufsize _ (m_s5_geom _ _ (proj1 A1) Hm0)) as L0; subst e; lia | exact A3]|].
  split; [exact A4|]. split; [exact A5|]. exact A6.
Qed.
