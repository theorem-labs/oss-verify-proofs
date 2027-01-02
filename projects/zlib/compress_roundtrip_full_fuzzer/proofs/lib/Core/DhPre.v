(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DhPre — the pieces the deflate_huff walk needs beside the fast walk's (J2-S2).

    WRITTEN by                               ; do not edit by hand.

    deflate_huff ([deflate.c:2109-2139]) emits one literal per trip and never touches the hash: no
    [insert_string], no UPDATE_HASH.  So [ins_h] goes stale as [strstart] advances, and SwTally.SyncOK (part of
    DsInv's ChainCl) only holds while [lookahead < MIN_MATCH], in particular at every fill (deflate_huff fills only
    at [lookahead = 0]) and at the break.  The walk therefore carries [DsInvH]: DsInv after SOME [ins_h].
    [dsinv_of_dsinvh_short] gives DsInv back at short lookahead.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwDrain.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm fst snd].

Theorem dsinv_fill_if : forall b g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  exists slid' Ins',
    DsInv g wrap slid' Ins' toks (fill_if b s)
    /\ StepPres g slid slid' (d_ls s) (d_ls (fill_if b s))
                (d_strm s) (d_strm (fill_if b s))
    /\ d_ts (fill_if b s) = d_ts s
    /\ d_status (fill_if b s) = d_status s
    /\ d_cfg (fill_if b s) = d_cfg s
    /\ d_wrap (fill_if b s) = d_wrap s.
Proof.
  intros b g wbits hbits wrap slid Ins toks s Hg HI.
  pose proof (di_win _ _ _ _ _ _ HI) as HW.
  pose proof (di_ck _ _ _ _ _ _ HI) as HK.
  pose proof (di_chain _ _ _ _ _ _ HI) as HC.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  unfold fill_if.
  destruct b.
  - (* a real fill *)
    rewrite Ecfg, Ewrap.
    destruct (fill_window_pres g wrap (d_ls s) (d_strm s) slid
                (g2_geom _ _ _ Hg) HW HK) as (slid1 & HP & HK1).
    destruct (fill_window_chain g wbits hbits wrap (d_ls s) (d_strm s) slid
                Ins Hg HW HK HC) as (Ins1 & HC1).
    exists slid1, Ins1.
    split;
      [| split;
         [exact HP
         | dsimp; repeat split;
           first [reflexivity | exact Ecfg | exact Ewrap]]].
    constructor; dsimp; try (rewrite Ecfg + rewrite Ewrap; reflexivity);
      try reflexivity.
    + exact (sp_inv _ _ _ _ _ _ _ HP).
    + exact HK1.
    + exact HC1.
    + exact (di_buf _ _ _ _ _ _ HI).
    + exact (di_freq _ _ _ _ _ _ HI).
    + exact (di_enc _ _ _ _ _ _ HI).
    + apply (res_steppres g slid slid1 (d_ls s) _ (d_strm s) _ toks HW HP).
      * exact (di_bb0 _ _ _ _ _ _ HI).
      * exact (di_bble _ _ _ _ _ _ HI).
      * destruct (di_ma _ _ _ _ _ _ HI) as [E|E]; lia.
      * exact (di_res _ _ _ _ _ _ HI).
    + pose proof (sp_bs _ _ _ _ _ _ _ HP).
      pose proof (di_bb0 _ _ _ _ _ _ HI). lia.
    + (* blockstart <= strstart - matchavail, via conserved input indices *)
      pose proof (sp_bs _ _ _ _ _ _ _ HP).
      pose proof (sp_ss _ _ _ _ _ _ _ HP).
      pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
      pose proof (di_bble _ _ _ _ _ _ HI).
      rewrite Ema. lia.
    + pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
      rewrite Ema. exact (di_ma _ _ _ _ _ _ HI).
    + (* the pending literal stays in-window: unchanged strstart, or the
         post-slide strstart is >= MAX_DIST >= 250 *)
      pose proof (sp_ma _ _ _ _ _ _ _ HP) as Ema.
      pose proof (sp_sslb _ _ _ _ _ _ _ HP) as Esslb.
      pose proof (di_ma1 _ _ _ _ _ _ HI) as Hma1.
      pose proof (go_maxd _ (g2_geom _ _ _ Hg)).
      pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)).
      rewrite Ema. intros E1.
      destruct Esslb as [E|E]; [rewrite E; exact (Hma1 E1) | lia].
    + apply (matchcand_steppres g slid slid1 (d_ls s) _ (d_strm s) _ HW HP).
      exact (di_cand _ _ _ _ _ _ HI).
    + rewrite (sp_pl _ _ _ _ _ _ _ HP). exact (di_pl _ _ _ _ _ _ HI).
    + rewrite (sp_ml _ _ _ _ _ _ _ HP). exact (di_ml _ _ _ _ _ _ HI).
    + exact (di_sn _ _ _ _ _ _ HI).
  - (* no fill: identity *)
    exists slid, Ins.
    split; [exact HI|].
    split; [apply steppres_refl; exact HW|].
    repeat split; first [reflexivity | exact Ecfg | exact Ewrap].
Qed.


(** deflate_huff's fill guard and its drain: a fill at lookahead 0 that leaves lookahead 0 consumed all input. *)
Lemma dh_fill_drain : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  ls_lookahead (d_ls s) = 0 ->
  ls_lookahead (d_ls (dh_fill s)) = 0 ->
  zs_in (d_strm (dh_fill s)) = [].
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Hla0 Hla1.
  pose proof (di_win _ _ _ _ _ _ HI) as HW.
  pose proof (di_ck _ _ _ _ _ _ HI) as HK.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  unfold dh_fill, dh_need in *. rewrite Hla0 in *. cbn [Z.eqb] in *.
  unfold fill_if in *. cbv zeta in *.
  cbn [d_ls d_strm setD_ls setD_strm fst snd] in Hla1 |- *.
  rewrite Ecfg, Ewrap in *.
  apply (fill_window_drain g wrap (d_ls s) (d_strm s) slid (g2_geom _ _ _ Hg) HW HK);
    unfold MIN_LOOKAHEAD; lia.
Qed.

(** DsInv up to [ins_h]. *)
Definition DsInvH (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (s : DSt) : Prop :=
  exists h, DsInv g wrap slid Ins toks (setD_ls (setL_insh h (d_ls s)) s).

Lemma setL_insh_self : forall l, setL_insh (ls_insh l) l = l.
Proof. intros []. reflexivity. Qed.

Lemma setD_ls_self : forall s, setD_ls (d_ls s) s = s.
Proof. intros []. reflexivity. Qed.

Lemma dsinvh_of_dsinv : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s -> DsInvH g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s H. exists (ls_insh (d_ls s)).
  rewrite setL_insh_self, setD_ls_self. exact H.
Qed.

(** At short lookahead the stale [ins_h] is harmless: SyncOK's premise fails. *)
Lemma dsinv_of_dsinvh_short : forall g wrap slid Ins toks s,
  DsInvH g wrap slid Ins toks s -> ls_lookahead (d_ls s) < MIN_MATCH -> DsInv g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s [h H] Hla.
  destruct H as [Hcfg Hwrap Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  cbn [d_cfg d_wrap d_ts d_ls d_strm setD_ls setL_insh ls_window ls_prev ls_head ls_insh ls_blockstart
       ls_matchlen ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead ls_prevlen ls_insert
       ls_highwater ls_windowsize] in *.
  constructor; try assumption.
  - destruct Hwin. constructor; assumption.
  - destruct Hch as [Hci Hhi Hi0 _]. constructor; try assumption.
    unfold SyncOK. intros _ Hm. lia.
Qed.

(** deflate_huff zeroes [match_length] each trip; DsInv survives it (the lazy candidate becomes vacuous). *)
Lemma dsinv_ml0 : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s -> DsInv g wrap slid Ins toks (setD_ls (setL_matchlen 0 (d_ls s)) s).
Proof.
  intros g wrap slid Ins toks s H.
  destruct H as [Hcfg Hwrap Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  constructor;
    cbn [d_cfg d_wrap d_ts d_ls d_strm setD_ls setL_matchlen ls_window ls_prev ls_head ls_insh ls_blockstart
         ls_matchlen ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead ls_prevlen ls_insert
         ls_highwater ls_windowsize] in *; try assumption.
  - destruct Hwin. constructor; assumption.
  - destruct Hch as [Hci Hhi Hi0 Hsy]. constructor; try assumption.
  - unfold MatchCand. cbn [ls_matchlen setL_matchlen]. unfold MIN_MATCH. intros H3. lia.
  - unfold MAX_MATCH. lia.
Qed.

(** [ins_h] rides through the pending flush and the block flush untouched. *)
Lemma flush_pending_setls : forall X s, flush_pending (setD_ls X s) = setD_ls X (flush_pending s).
Proof.
  intros X s. unfold flush_pending. cbv zeta. cbn [d_ts d_strm setD_ls].
  destruct (Z.eqb _ 0); reflexivity.
Qed.

Lemma flush_pending_ls : forall s, d_ls (flush_pending s) = d_ls s.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  destruct (Z.eqb _ 0); reflexivity.
Qed.

Lemma flush_block_only_insh : forall last h s,
  flush_block_only last (setD_ls (setL_insh h (d_ls s)) s)
  = setD_ls (setL_insh h (d_ls (flush_block_only last s))) (flush_block_only last s).
Proof.
  intros last h s. unfold flush_block_only. cbv zeta.
  cbn [d_ls d_cfg d_strm d_ts setD_ls setL_insh ls_blockstart ls_strstart ls_window].
  set (r := tr_flush_block _ _ last (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) (zs_datatype (d_strm s)) (d_ts s)).
  set (s1 := setD_ts (snd r) (setD_strm (setZ_datatype (fst r) (d_strm s)) s)).
  replace (setD_ts (snd r) (setD_strm (setZ_datatype (fst r) (d_strm s)) (setD_ls (setL_insh h (d_ls s)) s)))
    with (setD_ls (setL_insh h (d_ls s)) s1) by reflexivity.
  rewrite !flush_pending_setls.
  reflexivity.
Qed.

(** The dispatch at Z_HUFFMAN_ONLY (any level but 0) runs deflate_huff. *)
Lemma dispatch_huff : forall s,
  dg_level (d_cfg s) <> 0 ->
  dg_strategy (d_cfg s) = Z_HUFFMAN_ONLY ->
  dispatch Z_FINISH s = deflate_huff Z_FINISH s.
Proof.
  intros s Hl Hs. unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) Hl), Hs.
  change (Z.eqb Z_HUFFMAN_ONLY Z_HUFFMAN_ONLY) with true. cbv iota. reflexivity.
Qed.

