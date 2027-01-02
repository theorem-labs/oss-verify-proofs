(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DrFill — fill_window reads neither [ins_h] nor [match_start] when [insert = 0] (J2-S3).

    OWNER:              (J2-S3 RT half,           ).

    deflate_rle fills whenever [lookahead <= MAX_MATCH] and never rolls [ins_h] or sets [match_start] (its runs have
    distance 1 by construction), so it can fill with both fields stale.  With [insert = 0] (ChainCl.cc_ins0),
    fill_window only WRITES [ins_h] ([fw_seed]) and only SHIFTS [match_start] (the slide); every other field of its
    result is the same whatever those two fields start as.  [fill_if_ims]: the fill of a state with
    [ins_h := h; match_start := m] is the fill of the state, up to those two fields.

    TRUST BOUNDARY: pure Gallina. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize fst snd] in *.

(** [ins_h := h; match_start := m]. *)
Definition rset (h m : Z) (l : LSt) : LSt := setL_matchstart m (setL_insh h l).

(** Two LSt equal but for [ins_h] and [match_start]. *)
Definition ieq (a b : LSt) : Prop := rset 0 0 a = rset 0 0 b.

Lemma ieq_rset : forall h m l, ieq (rset h m l) l.
Proof. intros h m l. reflexivity. Qed.

Lemma ieq_witness : forall a b, ieq a b -> a = rset (ls_insh a) (ls_matchstart a) b.
Proof.
  intros [w p hd i bs ml pm ma ss ms la pl ins hw ws] [w' p' hd' i' bs' ml' pm' ma' ss' ms' la' pl' ins' hw' ws'] H.
  unfold ieq, rset, setL_insh, setL_matchstart in H. cbn in H. injection H; intros; subst. reflexivity.
Qed.

Lemma fw_insert_ins0 : forall f g str l, ls_insert l = 0 -> fw_insert f g str l = l.
Proof. intros [|f] g str l H; cbn [fw_insert]; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma fw_seed_ieq : forall g a b, ieq a b -> ls_insert b = 0 -> ieq (fw_seed g a) (fw_seed g b).
Proof.
  intros g a b Hab Hb.
  rewrite (ieq_witness a b Hab). unfold rset.
  unfold fw_seed. lsimp. rewrite Hb.
  destruct (Z.leb MIN_MATCH (ls_lookahead b + 0)).
  - rewrite !fw_insert_ins0 by (lsimp; exact Hb). reflexivity.
  - reflexivity.
Qed.

Lemma fw_seed_ins : forall g l, ls_insert l = 0 -> ls_insert (fw_seed g l) = 0.
Proof.
  intros g l H. unfold fw_seed. destruct (Z.leb MIN_MATCH _).
  - rewrite fw_insert_ins0 by (lsimp; exact H). lsimp. exact H.
  - exact H.
Qed.

Lemma fw_seed_ss : forall g l, ls_insert l = 0 -> ls_strstart (fw_seed g l) = ls_strstart l.
Proof.
  intros g l H. unfold fw_seed. destruct (Z.leb MIN_MATCH _).
  - rewrite fw_insert_ins0 by (lsimp; exact H). lsimp. reflexivity.
  - reflexivity.
Qed.

Lemma fw_step_ieq : forall g wrap a b st,
  ieq a b -> ls_insert b = 0 -> 0 <= dg_max_dist g -> 0 <= ls_strstart b ->
  fst (fst (fw_step g wrap a st)) = fst (fst (fw_step g wrap b st))
  /\ ieq (snd (fst (fw_step g wrap a st))) (snd (fst (fw_step g wrap b st)))
  /\ snd (fw_step g wrap a st) = snd (fw_step g wrap b st)
  /\ ls_insert (snd (fst (fw_step g wrap b st))) = 0
  /\ 0 <= ls_strstart (snd (fst (fw_step g wrap b st))).
Proof.
  intros g wrap a b st Hab Hb Hmd Hss.
  rewrite (ieq_witness a b Hab). unfold rset.
  set (h := ls_insh a). set (m := ls_matchstart a). clearbody h m.
  unfold fw_step. cbv zeta. lsimp.
  destruct (Z.leb (dg_w_size g + dg_max_dist g) (ls_strstart b)) eqn:Es; lsimp.
  - apply Z.leb_le in Es.
    rewrite Hb.
    replace (Z.ltb (ls_strstart b - dg_w_size g) 0) with false by (symmetry; apply Z.ltb_ge; lia).
    lsimp.
    destruct (Z.eqb (zlen (zs_in st)) 0); lsimp.
    + unfold slide_hash. lsimp. repeat split; try reflexivity; [exact Hb | lia].
    + unfold slide_hash. lsimp.
      repeat split; try reflexivity.
      * apply fw_seed_ieq; [reflexivity | lsimp; exact Hb].
      * apply fw_seed_ins. lsimp. exact Hb.
      * rewrite fw_seed_ss by (lsimp; exact Hb). lsimp. lia.
  - destruct (Z.eqb (zlen (zs_in st)) 0); lsimp.
    + repeat split; try reflexivity; [exact Hb | lia].
    + repeat split; try reflexivity.
      * apply fw_seed_ieq; [reflexivity | lsimp; exact Hb].
      * apply fw_seed_ins. lsimp. exact Hb.
      * rewrite fw_seed_ss by (lsimp; exact Hb). lsimp. lia.
Qed.

Lemma fw_loop_ieq : forall fuel g wrap a b st,
  ieq a b -> ls_insert b = 0 -> 0 <= dg_max_dist g -> 0 <= ls_strstart b ->
  ieq (fst (fw_loop fuel g wrap a st)) (fst (fw_loop fuel g wrap b st))
  /\ snd (fw_loop fuel g wrap a st) = snd (fw_loop fuel g wrap b st).
Proof.
  induction fuel as [|f IH]; intros g wrap a b st Hab Hb Hmd Hss.
  - cbn [fw_loop fst snd]. split; [exact Hab | reflexivity].
  - cbn [fw_loop].
    destruct (fw_step_ieq g wrap a b st Hab Hb Hmd Hss) as (E1 & E2 & E3 & Hb' & Hss').
    destruct (fw_step g wrap a st) as [[ba la] sta].
    destruct (fw_step g wrap b st) as [[bb lb] stb].
    cbn [fst snd] in *. subst ba sta.
    destruct bb.
    + cbn [fst snd]. split; [exact E2 | reflexivity].
    + assert (Ela : ls_lookahead la = ls_lookahead lb)
        by (rewrite (ieq_witness la lb E2); reflexivity).
      rewrite Ela.
      destruct ((Z.ltb (ls_lookahead lb) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in stb)) 0)).
      * exact (IH g wrap la lb stb E2 Hb' Hmd Hss').
      * cbn [fst snd]. split; [exact E2 | reflexivity].
Qed.

Lemma fw_highwater_ieq : forall a b, ieq a b -> ieq (fw_highwater a) (fw_highwater b).
Proof.
  intros a b Hab. rewrite (ieq_witness a b Hab). unfold rset.
  set (h := ls_insh a). set (m := ls_matchstart a). clearbody h m.
  unfold fw_highwater. lsimp.
  destruct (Z.ltb (ls_highwater b) (ls_windowsize b)); [|reflexivity].
  destruct (Z.ltb (ls_highwater b) (ls_strstart b + ls_lookahead b)); [reflexivity|].
  destruct (Z.ltb (ls_highwater b) (ls_strstart b + ls_lookahead b + WIN_INIT)); reflexivity.
Qed.

Lemma fill_window_ieq : forall g wrap h m l st,
  ls_insert l = 0 -> 0 <= dg_max_dist g -> 0 <= ls_strstart l ->
  ieq (fst (fill_window g wrap (rset h m l) st)) (fst (fill_window g wrap l st))
  /\ snd (fill_window g wrap (rset h m l) st) = snd (fill_window g wrap l st).
Proof.
  intros g wrap h m l st Hi Hmd Hss.
  unfold fill_window. cbn [fst snd].
  destruct (fw_loop_ieq (Z.to_nat (zlen (zs_in st)) + 2) g wrap (rset h m l) l st (ieq_rset h m l) Hi Hmd Hss)
    as (E1 & E2).
  split; [apply fw_highwater_ieq; exact E1 | exact E2].
Qed.

(** The fill of a state with [ins_h := h; match_start := m] is the fill of the state, up to those two fields. *)
Lemma fill_if_ims : forall b h m s,
  ls_insert (d_ls s) = 0 -> 0 <= dg_max_dist (d_cfg s) -> 0 <= ls_strstart (d_ls s) ->
  exists h' m', fill_if b (setD_ls (rset h m (d_ls s)) s)
                = setD_ls (rset h' m' (d_ls (fill_if b s))) (fill_if b s).
Proof.
  intros b h m s Hi Hmd Hss.
  unfold fill_if. destruct b.
  - cbv zeta. cbn [d_cfg d_wrap d_ls d_strm setD_ls setD_strm].
    destruct (fill_window_ieq (d_cfg s) (d_wrap s) h m (d_ls s) (d_strm s) Hi Hmd Hss) as (E1 & E2).
    set (X := fst (fill_window (d_cfg s) (d_wrap s) (rset h m (d_ls s)) (d_strm s))) in *.
    exists (ls_insh X), (ls_matchstart X).
    rewrite (ieq_witness _ _ E1) at 1. rewrite E2. reflexivity.
  - exists h, m. reflexivity.
Qed.

(** ... and through the block flush, which reads neither. *)
Lemma flush_pending_setls_r : forall X s, flush_pending (setD_ls X s) = setD_ls X (flush_pending s).
Proof.
  intros X s. unfold flush_pending. cbv zeta. cbn [d_ts d_strm setD_ls].
  destruct (Z.eqb _ 0); reflexivity.
Qed.

Lemma flush_block_only_ims : forall last h m s,
  flush_block_only last (setD_ls (rset h m (d_ls s)) s)
  = setD_ls (rset h m (d_ls (flush_block_only last s))) (flush_block_only last s).
Proof.
  intros last h m s. unfold flush_block_only, rset. cbv zeta.
  cbn [d_ls d_cfg d_strm d_ts setD_ls setL_insh setL_matchstart ls_blockstart ls_strstart ls_window].
  set (r := tr_flush_block _ _ last (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) (zs_datatype (d_strm s)) (d_ts s)).
  set (s1 := setD_ts (snd r) (setD_strm (setZ_datatype (fst r) (d_strm s)) s)).
  replace (setD_ts (snd r) (setD_strm (setZ_datatype (fst r) (d_strm s))
             (setD_ls (setL_matchstart m (setL_insh h (d_ls s))) s)))
    with (setD_ls (setL_matchstart m (setL_insh h (d_ls s))) s1) by reflexivity.
  rewrite !flush_pending_setls_r.
  reflexivity.
Qed.

