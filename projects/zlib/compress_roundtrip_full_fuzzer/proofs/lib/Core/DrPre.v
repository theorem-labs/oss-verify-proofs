(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DrPre — the pieces the deflate_rle walk needs beside the fast walk's (J2-S3).

    OWNER:              (J2-S3 RT half,           ).

    deflate_rle ([deflate.c:2038-2103]) never rolls [ins_h] and never sets [match_start] (its runs are distance 1),
    so the walk carries [DsInvR]: DsInv after SOME [ins_h] and [match_start] (DrFill.rset).  SwTally.SyncOK and
    MatchCand, the only DsInv parts that read those fields, hold vacuously at short lookahead / short match_length
    ([dsinv_of_dsinvr_short]).  The fill is SwInv.dsinv_fill (via DhPre.dsinv_fill_if) at the witness state, read
    back by DrFill.fill_if_ims.  Also: deflate_rle's run length ([rle_run_spec]), its drain, its dispatch.

    TRUST BOUNDARY: pure Gallina. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwDrain Core.DhPre Core.DrFill.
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
       setL_highwater setL_windowsize
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm rset fst snd] in *.

(** DsInv up to [ins_h] and [match_start]. *)
Definition DsInvR (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (s : DSt) : Prop :=
  exists h m, DsInv g wrap slid Ins toks (setD_ls (rset h m (d_ls s)) s).

Lemma rset_self : forall l, rset (ls_insh l) (ls_matchstart l) l = l.
Proof. intros []. reflexivity. Qed.

Lemma dsinvr_of_dsinv : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s -> DsInvR g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s H. exists (ls_insh (d_ls s)), (ls_matchstart (d_ls s)).
  rewrite rset_self, setD_ls_self. exact H.
Qed.

Lemma dsinv_of_dsinvr_short : forall g wrap slid Ins toks s,
  DsInvR g wrap slid Ins toks s -> ls_lookahead (d_ls s) < MIN_MATCH -> ls_matchlen (d_ls s) < MIN_MATCH ->
  DsInv g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s [h [m H]] Hla Hml.
  destruct H as [Hcfg Hwrap Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml' Hsn].
  lsimp.
  constructor; try assumption.
  - destruct Hwin. constructor; assumption.
  - destruct Hch as [Hci Hhi Hi0 _]. constructor; try assumption.
    unfold SyncOK. intros _ Hm. lia.
  - unfold MatchCand. intros H3. lia.
Qed.

Lemma dsinvr_win : forall g wrap slid Ins toks s,
  DsInvR g wrap slid Ins toks s -> WinInv g slid (d_ls s) (d_strm s).
Proof.
  intros g wrap slid Ins toks s [h [m H]]. pose proof (di_win _ _ _ _ _ _ H) as HW.
  destruct HW. lsimp. constructor; assumption.
Qed.

Lemma dsinvr_cfg : forall g wrap slid Ins toks s, DsInvR g wrap slid Ins toks s -> d_cfg s = g.
Proof. intros g wrap slid Ins toks s [h [m H]]. exact (di_cfg _ _ _ _ _ _ H). Qed.

Lemma dsinvr_wrap : forall g wrap slid Ins toks s, DsInvR g wrap slid Ins toks s -> d_wrap s = wrap.
Proof. intros g wrap slid Ins toks s [h [m H]]. exact (di_wrap _ _ _ _ _ _ H). Qed.

Lemma dsinvr_bble : forall g wrap slid Ins toks s, DsInvR g wrap slid Ins toks s ->
  ls_blockstart (d_ls s) <= ls_strstart (d_ls s) - ls_matchavail (d_ls s).
Proof. intros g wrap slid Ins toks s [h [m H]]. exact (di_bble _ _ _ _ _ _ H). Qed.

Lemma dsinvr_ma : forall g wrap slid Ins toks s, DsInvR g wrap slid Ins toks s ->
  ls_matchavail (d_ls s) = 0 \/ ls_matchavail (d_ls s) = 1.
Proof. intros g wrap slid Ins toks s [h [m H]]. exact (di_ma _ _ _ _ _ _ H). Qed.

(** The fill, at the witness state, read back on the real one. *)
Lemma dsinvr_fill_if : forall b g wbits hbits wrap slid Ins toks s h m,
  GeomOk2 g wbits hbits ->
  0 <= dg_max_dist g ->
  DsInv g wrap slid Ins toks (setD_ls (rset h m (d_ls s)) s) ->
  exists slid1 Ins1 h' m',
    DsInv g wrap slid1 Ins1 toks (setD_ls (rset h' m' (d_ls (fill_if b s))) (fill_if b s))
    /\ StepPres g slid slid1 (rset h m (d_ls s)) (rset h' m' (d_ls (fill_if b s)))
                (d_strm s) (d_strm (fill_if b s))
    /\ d_ts (fill_if b s) = d_ts s
    /\ d_cfg (fill_if b s) = d_cfg s
    /\ d_wrap (fill_if b s) = d_wrap s.
Proof.
  intros b g wbits hbits wrap slid Ins toks s h m Hg Hmd HI.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg. lsimp.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI)) as Hi0. lsimp.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hss0. lsimp.
  destruct (dsinv_fill_if b g wbits hbits wrap slid Ins toks _ Hg HI)
    as (slid1 & Ins1 & HI1 & HP1 & Ets1 & Estat1 & Ecfg1 & Ewrap1).
  destruct (fill_if_ims b h m s Hi0 ltac:(rewrite Ecfg; exact Hmd) Hss0) as (h' & m' & E).
  rewrite E in HI1, HP1, Ets1, Ecfg1, Ewrap1.
  exists slid1, Ins1, h', m'.
  split; [exact HI1|].
  split; [exact HP1|].
  lsimp. split; [exact Ets1|]. split; [exact Ecfg1 | exact Ewrap1].
Qed.

(** deflate_rle's fill guard and its drain. *)
Lemma dr_fill_drain : forall g wbits hbits wrap slid Ins toks s h m,
  GeomOk2 g wbits hbits ->
  0 <= dg_max_dist g ->
  DsInv g wrap slid Ins toks (setD_ls (rset h m (d_ls s)) s) ->
  dr_need s = true ->
  ls_lookahead (d_ls (dr_fill s)) = 0 ->
  zs_in (d_strm (dr_fill s)) = [].
Proof.
  intros g wbits hbits wrap slid Ins toks s h m Hg Hmd HI Eneed Hla1.
  pose proof (di_win _ _ _ _ _ _ HI) as HW.
  pose proof (di_ck _ _ _ _ _ _ HI) as HK.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI)) as Hi0.
  lsimp.
  unfold dr_fill in *. rewrite Eneed in *.
  unfold dr_need in Eneed. apply Z.leb_le in Eneed.
  destruct (fill_if_ims true h m s Hi0 ltac:(rewrite Ecfg; exact Hmd) (wi_ss _ _ _ _ HW)) as (h' & m' & E).
  assert (Hsw : zs_in (d_strm (fill_if true (setD_ls (rset h m (d_ls s)) s))) = []).
  { unfold fill_if. cbv zeta. lsimp.
    rewrite Ecfg, Ewrap.
    apply (fill_window_drain g wrap (rset h m (d_ls s)) (d_strm s) slid (g2_geom _ _ _ Hg) HW HK).
    - unfold rset; lsimp. unfold MIN_LOOKAHEAD, MAX_MATCH in *. lia.
    - unfold rset.
      pose proof (f_equal (fun x => ls_lookahead (d_ls x)) E) as Ela. cbv beta in Ela.
      unfold fill_if in Ela, Hla1. cbv zeta in Ela, Hla1. lsimp.
      rewrite Ecfg, Ewrap in Ela, Hla1.
      unfold rset in Ela.
      unfold MIN_LOOKAHEAD. lia. }
  rewrite E in Hsw. lsimp. exact Hsw.
Qed.

(** The run length: [rle_run] counts bytes equal to [prev] from [base + j] on, capped at MAX_MATCH. *)
Lemma rle_run_spec : forall f w b p j,
  j <= MAX_MATCH ->
  j <= rle_run f w b p j <= MAX_MATCH
  /\ (forall k, j <= k < rle_run f w b p j -> w (b + k) = p).
Proof.
  induction f as [|f IH]; intros w b p j Hj.
  - cbn [rle_run]. split; [lia | intros k Hk; lia].
  - cbn [rle_run].
    destruct (Z.leb_spec MAX_MATCH j) as [Hm|Hm].
    + split; [lia | intros k Hk; lia].
    + destruct (Z.eqb_spec (w (b + j)) p) as [Ep|Ep].
      * destruct (IH w b p (j + 1) ltac:(lia)) as (Hr & Hk).
        split; [lia|].
        intros k Hk'. destruct (Z.eq_dec k j) as [->|Hne]; [exact Ep | apply Hk; lia].
      * split; [lia | intros k Hk; lia].
Qed.

(** The dispatch at Z_RLE (any level but 0) runs deflate_rle. *)
Lemma dispatch_rle : forall s,
  dg_level (d_cfg s) <> 0 ->
  dg_strategy (d_cfg s) = Z_RLE ->
  dispatch Z_FINISH s = deflate_rle Z_FINISH s.
Proof.
  intros s Hl Hs. unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) Hl), Hs.
  change (Z.eqb Z_RLE Z_HUFFMAN_ONLY) with false. change (Z.eqb Z_RLE Z_RLE) with true.
  cbv iota. reflexivity.
Qed.

