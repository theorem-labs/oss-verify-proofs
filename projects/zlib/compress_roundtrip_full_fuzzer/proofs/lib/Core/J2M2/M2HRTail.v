(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2HRTail — deflate_huff's and deflate_rle's tail at a flush marker (       ,           ; M2 at the
      huff / rle classes)

    deflate_huff and deflate_rle end through [ds_tail flush false false]: no pending literal to tally, and [insert]
    set to 0 (zlib's [s->insert = 0]).  So the state the tail flushes is the view [ins_view s] itself
    ([ds_tail_ff_eq]), and the tail reads no parked insert ([ds_tail_ff_view]).

    PROVED ([ds_tail_marker_ff]): from DsInv at the view at the loop's break (no lookahead, no pending literal),
                's M2Tail.[marker_from_s2] gives the marker tail: no event or one non-final event, the ledgers, and
    [DsInvP] after, with no token, the block starting at strstart.  The bundle it needs is [tail_bundle_ff]: M2Tail's
    [tail_s2_bundle] in its no-pending-literal case, with [insert] 0.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwArm2 Core.SwStep Core.SwTail Core.SwPend
  Core.ZRTreeState Core.DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Reset Core.J2M2.M2Pend
  Core.J2M2.M2Tail.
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
       setD_strm
       fst snd] in *.

(** ** 1. The tail is a flush of the view *)

Lemma ds_tail_ff_eq : forall flush s, flush <> Z_FINISH ->
  ds_tail flush false false s = marker_expr (ins_view s).
Proof.
  intros flush s Hf. unfold ds_tail, marker_expr, ins_view. cbv zeta. cbn [andb].
  replace (Z.eqb flush Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  reflexivity.
Qed.

Lemma ds_tail_ff_view : forall f s, ds_tail f false false (ins_view s) = ds_tail f false false s.
Proof.
  intros f [c st lf w ts l strm]. unfold ds_tail, ins_view. cbv zeta. cbn [andb].
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ls setD_ts setD_strm
       ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen ls_prevmatch ls_matchavail ls_strstart
       ls_matchstart ls_lookahead ls_prevlen ls_insert ls_highwater ls_windowsize setL_insert].
  reflexivity.
Qed.

(** ** 2. The bundle: no pending literal, [insert] 0 *)

Lemma tail_bundle_ff : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInv g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  ls_matchavail (d_ls s) = 0 ->
  s2_bundle g wrap slid Ins s s toks.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Hla0 Ema0.
  pose proof (di_win _ _ _ _ _ _ HI) as HW.
  pose proof (wi_ss _ _ _ _ HW) as Hss.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  pose proof (di_chain _ _ _ _ _ _ HI) as Hch.
  pose proof (cc_ins0 _ _ _ Hch) as Hins0.
  destruct (cc_inv _ _ _ Hch) as [_ _ Hfill _ _ _ _].
  pose proof (g2_se_hi _ _ _ Hg) as Hsehi.
  pose proof (matchlen_break _ _ _ _ _ _ HI Hla0) as Hml3.
  pose proof (di_pl _ _ _ _ _ _ HI) as Hpl.
  pose proof (di_ml _ _ _ _ _ _ HI) as Hml.
  pose proof (di_bb0 _ _ _ _ _ _ HI) as Hbb0.
  pose proof (di_bble _ _ _ _ _ _ HI) as Hbble.
  pose proof (di_sn _ _ _ _ _ _ HI) as Hsn.
  unfold s2_bundle.
  split; [exact Ecfg|]. split; [exact Ewrap|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact HW|].
  split; [exact (di_ck _ _ _ _ _ _ HI)|].
  split.
  { rewrite (setL_insert_eta _ Hins0). exact Hch. }
  split.
  { unfold pend_ok. rewrite Hins0. split; [lia|].
    intros p Hp. specialize (Hfill p Hp). rewrite Hla0 in Hfill. lia. }
  split; [exact (di_buf _ _ _ _ _ _ HI)|].
  split; [exact (di_freq _ _ _ _ _ _ HI)|].
  split; [exact (di_enc _ _ _ _ _ _ HI)|].
  split; [lia|].
  split; [exact Hbb0|].
  split; [rewrite Ema0 in Hbble; lia|].
  split.
  { pose proof (di_res _ _ _ _ _ _ HI) as Hres. rewrite Ema0, Z.sub_0_r in Hres. exact Hres. }
  split; [exact Ema0|].
  split; [exact Hla0|].
  split; [exact Hml3|].
  split; [exact Hpl|].
  split; [exact Hml|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [intros H; exact H|]. split; reflexivity.
Qed.

(** ** 3. The marker tail of deflate_huff / deflate_rle *)

(** D1b (mmap-port): [ds_tail_marker_ff] plus D2's window clause on the events, from the walk's tokens. *)
Theorem ds_tail_marker_ff_w : forall g wbits hbits wrap slid Ins toks s flush,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks (ins_view s) ->
  ls_lookahead (d_ls s) = 0 ->
  ls_matchavail (d_ls s) = 0 ->
  0 <= zs_availout (d_strm s) ->
  flush <> Z_FINISH ->
  exists evs bs s',
    ds_tail flush false false s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = ins_view s) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid + ls_strstart (d_ls s))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s)
    /\ zs_in (d_strm s') = zs_in (d_strm s)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s flush Hg HI Hla Hma Havo Hf.
  rewrite (ds_tail_ff_eq flush s Hf).
  assert (Hlav : ls_lookahead (d_ls (ins_view s)) = 0) by (unfold ins_view; lsimp; exact Hla).
  assert (Hmav : ls_matchavail (d_ls (ins_view s)) = 0) by (unfold ins_view; lsimp; exact Hma).
  pose proof (tail_bundle_ff g wbits hbits wrap slid Ins toks (ins_view s) Hg HI Hlav Hmav) as HB.
  destruct (marker_from_s2_w g wbits hbits wrap slid Ins (ins_view s) (ins_view s) toks Hg HB
              ltac:(unfold ins_view; lsimp; exact Havo))
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst & Hsnap & Epl & Eml & HWe).
  exists evs, bs, s'.
  unfold ins_view in Hch, Htile, Hbs', Hss', Hdn, Hin, Hti, Hst, Hsnap, Epl, Eml. lsimp.
  split; [exact E|]. split; [exact Hbs|]. split; [exact Hevs|]. split; [exact Hch|]. split; [exact Htile|].
  split; [exact Hinv|]. split; [exact Hbs'|]. split; [exact Hss'|]. split; [exact Hla'|]. split; [exact Hma'|].
  split; [exact Hdn|]. split; [exact Hin|]. split; [exact Hti|]. split; [exact Havo'|]. split; [exact Hst|].
  split; [exact Hsnap|]. split; [exact Epl|]. split; [exact Eml | exact HWe].
Qed.

Theorem ds_tail_marker_ff : forall g wbits hbits wrap slid Ins toks s flush,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks (ins_view s) ->
  ls_lookahead (d_ls s) = 0 ->
  ls_matchavail (d_ls s) = 0 ->
  0 <= zs_availout (d_strm s) ->
  flush <> Z_FINISH ->
  exists evs bs s',
    ds_tail flush false false s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = ins_view s) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid + ls_strstart (d_ls s))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s)
    /\ zs_in (d_strm s') = zs_in (d_strm s)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s).
Proof.
  intros g wbits hbits wrap slid Ins toks s flush Hg HI Hla Hma Havo Hf.
  destruct (ds_tail_marker_ff_w g wbits hbits wrap slid Ins toks s flush Hg HI Hla Hma Havo Hf)
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst & Hsnap & Epl & Eml & _).
  exists evs, bs, s'.
  exact (conj E (conj Hbs (conj Hevs (conj Hch (conj Htile (conj Hinv (conj Hbs' (conj Hss' (conj Hla'
          (conj Hma' (conj Hdn (conj Hin (conj Hti (conj Havo' (conj Hst (conj Hsnap (conj Epl Eml))))))))))))))))).
Qed.

