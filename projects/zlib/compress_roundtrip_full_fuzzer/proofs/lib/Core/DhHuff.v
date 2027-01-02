(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DhHuff — the deflate_huff walk: [deflate_huff] at [Z_FINISH], whole call (J2-S2).

    WRITTEN by                                 from DfFast.v (checked substitutions: dh_* / deflate_huff for df_* / deflate_fast, DsInvH, the
    tail SwTailS.ds_tail_finish_si false).

    (was: DfFast — the fast-path walk, part F7: [deflate_fast] at [Z_FINISH],
      whole-call.

    OWNER: q5-emitter (GAP7 D1).  TRUST BOUNDARY: pure Gallina.
    Mirror of [SwSlow.deflate_slow_finish]: [df_loop] under its static
    fuel, then the SHARED [ds_tail].  The [DfSnap] thread rides via
    [SwTail]'s counter-bundle conjunct. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.SwLoop Core.SwTail
  Core.ZRTreeState Core.DfArm Core.DfIns Core.DfArm1 Core.DfArm2 Core.DfStep Core.DfLoop Core.DfFast Core.SwTailS
  Core.DhPre Core.DhStep Core.DhLoop Core.SwLit.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** With no pending literal, the tail's emit flag is irrelevant. *)
(** DsInvH's projections the loop and the call read. *)
Lemma dsinvh_bble : forall g wrap slid Ins toks s, DsInvH g wrap slid Ins toks s ->
  ls_blockstart (d_ls s) <= ls_strstart (d_ls s) - ls_matchavail (d_ls s).
Proof. intros g wrap slid Ins toks s [h H]. exact (di_bble _ _ _ _ _ _ H). Qed.

Lemma dsinvh_ma : forall g wrap slid Ins toks s, DsInvH g wrap slid Ins toks s ->
  ls_matchavail (d_ls s) = 0 \/ ls_matchavail (d_ls s) = 1.
Proof. intros g wrap slid Ins toks s [h H]. exact (di_ma _ _ _ _ _ _ H). Qed.

(** ** D3 (a) huff (g-residue,           ): literal blocks and their spans *)

(** [BufToks] reads one token list from a buffer extent. *)
Lemma buftoks_det : forall sym sx n t1, BufToks sym sx n t1 ->
  forall t2, BufToks sym sx n t2 -> t1 = t2.
Proof.
  intros sym sx n t1 H1.
  induction H1 as [sx|sx n r1 H1 IH]; intros t2 H2.
  - destruct t2 as [|t r2]; [reflexivity|].
    apply buftoks_cons_inv in H2. destruct H2 as (_ & H2).
    apply buftoks_extent in H2. lia.
  - destruct t2 as [|t r2].
    + apply buftoks_extent in H1. apply buftoks_extent in H2.
      cbn [length] in H2. lia.
    + apply buftoks_cons_inv in H2. destruct H2 as (Et & H2). subst t.
      f_equal. exact (IH _ H2).
Qed.

(** The tail's block is the queue, plus at most one pending literal. *)
Lemma tail_ev_lit : forall g wbits hbits wrap slid Ins toks s done ev,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  EvOk g wrap done ev ->
  fe_s ev = sw_tail_s2_si false s ->
  Forall LitTok toks -> Forall LitTok (fe_toks ev).
Proof.
  intros g wbits hbits wrap slid Ins toks s done ev Hg HI HE Efs Hl.
  destruct HE as (_ & _ & Hb & _).
  rewrite Efs in Hb.
  pose proof (di_buf _ _ _ _ _ _ HI) as Hb0.
  unfold sw_tail_s2_si in Hb. cbv zeta in Hb.
  destruct (Z.eqb (ls_matchavail (d_ls s)) 0) eqn:Ema;
    cbn [andb negb] in Hb; cbv iota in Hb.
  - cbn [d_ts setD_ls] in Hb.
    rewrite (buftoks_det _ _ _ _ Hb _ Hb0). exact Hl.
  - cbn [d_ts setD_ls setD_ts] in Hb.
    pose proof (buftoks_extent _ _ _ _ Hb0) as Hext.
    pose proof (di_sn _ _ _ _ _ _ HI) as Hsn.
    pose proof (g2_se_hi _ _ _ Hg) as Hse.
    destruct (tr_tally_lit_step (ls_window (d_ls s) (ls_strstart (d_ls s) - 1))
                (dg_sym_end (d_cfg s)) (d_ts s) toks
                ltac:(lia) ltac:(lia) Hb0 (di_freq _ _ _ _ _ _ HI)) as (Hb1 & _).
    rewrite (buftoks_det _ _ _ _ Hb _ Hb1).
    apply Forall_app. split; [exact Hl | constructor; [exact I | apply Forall_nil]].
Qed.

(** A literals-only token list resolves to one more byte per token. *)
Lemma resolve_lits : forall ts out, Forall LitTok ts ->
  exists r, resolve out ts = Some r /\ length r = (length out + length ts)%nat.
Proof.
  induction ts as [|t ts IH]; intros out Hl.
  - exists out. split; [reflexivity | cbn [length]; lia].
  - pose proof (Forall_inv Hl) as Ht. pose proof (Forall_inv_tail Hl) as Hts.
    destruct t as [b|len dist]; [|destruct Ht].
    destruct (IH (out ++ [u8 b]) Hts) as (r & Er & Lr).
    exists r. split.
    + cbn [resolve resolve_tok]. exact Er.
    + rewrite Lr, length_app. cbn [length]. lia.
Qed.

(** A literal block spans its token count, at most [dg_sym_end g / 3 <= 65533] (SwTally.g2_se_hi). *)
Lemma spanok_of_lit : forall g wbits hbits wrap done ev,
  GeomOk2 g wbits hbits -> EvOk g wrap done ev -> Forall LitTok (fe_toks ev) -> SpanOk ev.
Proof.
  intros g wbits hbits wrap done ev Hg HE Hl _.
  destruct HE as (_ & _ & Hb & _ & _ & Hsn & Hse & Hend & Hres & _).
  pose proof (buftoks_extent _ _ _ _ Hb) as Hext.
  pose proof (g2_se_hi _ _ _ Hg) as Hhi.
  destruct (resolve_lits _ (firstn (Z.to_nat (fe_start ev)) done) Hl) as (r & Er & Lr).
  rewrite Hres in Er. injection Er as Er. subst r.
  rewrite !length_firstn in Lr.
  unfold zlen in Hend.
  lia.
Qed.

Lemma lit_spanok_all : forall g wbits hbits wrap done evs,
  GeomOk2 g wbits hbits -> Forall (EvOk g wrap done) evs ->
  Forall (fun ev => Forall LitTok (fe_toks ev)) evs -> Forall SpanOk evs.
Proof.
  intros g wbits hbits wrap done evs Hg HE.
  induction HE as [|ev evs Hev HE IH]; intros Hl; [apply Forall_nil|].
  constructor.
  - exact (spanok_of_lit _ _ _ _ _ _ Hg Hev (Forall_inv Hl)).
  - exact (IH (Forall_inv_tail Hl)).
Qed.

Theorem deflate_huff_finish : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_huff Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s))
                   (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s'))
                   (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s')
       = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0
            /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s))
                          (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = []
            /\ zs_done (d_strm s')
               = zs_done (d_strm s) ++ zs_in (d_strm s)
            /\ CkInv wrap (d_strm s')
            /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) ))
       \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0
           /\ Forall (fun e => fe_last e = 0) evs) )
    /\ d_wrap s' = d_wrap s
    /\ d_cfg s' = d_cfg s
    /\ (exists te, EvTile evs (slid + ls_blockstart (d_ls s)) te
                   /\ te <= zlen (zs_done (d_strm s')))
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s')
        /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (0 < dg_level g -> Forall (fun ev =>
         (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g)
         /\ (ls_blockstart (d_ls (fe_s ev)) < 0 ->
             dg_max_dist g < fe_end ev - fe_start ev)) evs)
    /\ BsFloor g s'
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
    (* D3 (a) huff (g-residue): every flushed block holds only literals, so each spans fewer than 65536 bytes *)
    /\ (Forall LitTok toks ->
        Forall (fun ev => Forall LitTok (fe_toks ev)) evs /\ Forall SpanOk evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  pose proof (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI)) as Hla0.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0.
  destruct (dh_loop_finish (ds_fuel s) g wbits hbits wrap slid Ins toks s
              Hg HI HBsf HSide Havo
              ltac:(unfold ds_fuel;
                    rewrite Nat2Z.inj_add, Z2Nat.id by lia;
                    cbn [Z.of_nat]; lia))
    as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1
        & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1 & HTl1 & Hout & HSnapl
        & HEvX1 & HBsf1 & HWinL & HLitL).
  unfold deflate_huff.
  rewrite Erun.
  destruct Hout as [(Eob & Ela0' & Ein0 & Havo1 & _) | (Eob & Eavo0)].
  - (* the loop BROKE: run the tail *)
    subst ob. cbv iota.
    rewrite (ds_tail_epl_irrelevant Z_FINISH false s1 (proj1 HSide1)).
    pose proof (dsinv_of_dsinvh_short _ _ _ _ _ _ HI1 ltac:(rewrite Ela0'; unfold MIN_MATCH; lia)) as HD1.
    destruct (ds_tail_finish_si false g wbits hbits wrap slid1 Ins1 toks1 s1
                Hg HD1 Ela0' Havo1)
      as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf
          & Hcompf & Ednf & Einf & Etif & Havof & FKf & FWf & FCf & _
          & HSnapt & HTailF).
    pose proof (proj2 (proj2 HTailF)) as HTailW.
    exists bs, s', (evs1 ++ [ev]).
    split; [exact Etail|].
    split.
    { apply Forall_app. split.
      - rewrite Ednf. exact HFor1.
      - constructor; [exact HEvf | apply Forall_nil]. }
    split; [exact (evchain_app _ _ _ _ _ _ _ _ _ _ _ HCh1 HChf)|].
    assert (Hcons : zs_done (d_strm s') ++ zs_in (d_strm s')
                    = zs_done (d_strm s) ++ zs_in (d_strm s))
      by (rewrite Ednf, Einf; exact Hcons1).
    split; [exact Hcons|].
    split.
    { destruct Hdnx1 as (nd1 & E1).
      exists nd1. rewrite Ednf. exact E1. }
    split.
    { left.
      exists evs1, ev.
      split; [reflexivity|].
      split; [exact HLast1|].
      split; [exact Hlastf|].
      assert (Ein' : zs_in (d_strm s') = []) by (rewrite Einf; exact Ein0).
      assert (Edone' : zs_done (d_strm s')
                       = zs_done (d_strm s) ++ zs_in (d_strm s))
        by (rewrite <- Hcons, Ein', app_nil_r; reflexivity).
      split.
      { apply (evtile_app _ _ _ _ _ HTl1).
        rewrite Ednf.
        replace (zlen (zs_done (d_strm s1))) with
          (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
        exact HTlf. }
      split; [exact Ein'|].
      split; [exact Edone'|].
      split; [exact FKf|].
      split.
      { rewrite Etif, Ednf.
        pose proof (wi_totin _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI1)) as Hti1.
        exact Hti1. }
      destruct Hbs as [(Ebs & Eav0)|(Ebs & Hav1)].
      + left. split; [exact Ebs | exact Eav0].
      + right. split; [exact Ebs | exact Hav1]. }
    split.
    { rewrite FWf.
      pose proof (dsinvh_wrap _ _ _ _ _ _ HI1).
      pose proof (dsinvh_wrap _ _ _ _ _ _ HI).
      congruence. }
    split.
    { rewrite FCf.
      pose proof (dsinvh_cfg _ _ _ _ _ _ HI1).
      pose proof (dsinvh_cfg _ _ _ _ _ _ HI).
      congruence. }
    split.
    { exists (zlen (zs_done (d_strm s'))).
      split; [|lia].
      apply (evtile_app _ _ _ _ _ HTl1).
      rewrite Ednf.
      replace (zlen (zs_done (d_strm s1))) with
        (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
      exact HTlf. }
    split.
    { intros Hlv HSn.
      destruct (HSnapl Hlv HSn) as (HS1 & HF1).
      destruct (HSnapt Hlv HS1) as (HS2 & HFe).
      split; [exact HS2|].
      apply Forall_app.
      split; [exact HF1|].
      constructor; [exact HFe | apply Forall_nil]. }
    split.
    { intros Hlv.
      apply Forall_app.
      split; [exact (HEvX1 Hlv)|].
      constructor; [|apply Forall_nil].
      split.
      - intros E. rewrite E in Hlastf. discriminate Hlastf.
      - destruct HTailF as ((Ebsev & _) & _).
        cbn [EvTile] in HTlf.
        destruct HTlf as (Etfs & Etfe).
        intros Hneg.
        rewrite Ebsev in Hneg.
        pose proof (HBsf1 Hneg).
        rewrite Etfs, <- Etfe. lia. }
    split.
    { destruct HTailF as ((_ & Hbs') & _).
      intros Hneg. lia. }
    split.
    { intros Hw. destruct (HWinL Hw) as (Hw1 & HE1).
      apply Forall_app. split; [exact HE1|].
      constructor; [exact (HTailW Hw1) | apply Forall_nil]. }
    (* D3 (a): the loop's blocks by DhLoop, the tail's by [tail_ev_lit] *)
    intros Hl. destruct (HLitL Hl) as (Hl1 & HL1).
    assert (HLe : Forall (fun ev => Forall LitTok (fe_toks ev)) (evs1 ++ [ev])).
    { apply Forall_app. split; [exact HL1|].
      constructor; [|apply Forall_nil].
      exact (tail_ev_lit _ _ _ _ _ _ _ _ _ _ Hg HD1 HEvf (proj1 (proj2 HTailF)) Hl1). }
    split; [exact HLe|].
    refine (lit_spanok_all _ _ _ _ (zs_done (d_strm s')) _ Hg _ HLe).
    apply Forall_app. split.
    + rewrite Ednf. exact HFor1.
    + constructor; [exact HEvf | apply Forall_nil].
  - (* avail_out exhausted mid-loop *)
    subst ob. cbv iota.
    exists NeedMore, s1, evs1.
    split; [reflexivity|].
    split; [exact HFor1|].
    split; [exact HCh1|].
    split; [exact Hcons1|].
    split; [exact Hdnx1|].
    split.
    { right.
      split; [reflexivity|].
      split; [exact Eavo0 | exact HLast1]. }
    split.
    { pose proof (dsinvh_wrap _ _ _ _ _ _ HI1).
      pose proof (dsinvh_wrap _ _ _ _ _ _ HI).
      congruence. }
    split.
    { pose proof (dsinvh_cfg _ _ _ _ _ _ HI1).
      pose proof (dsinvh_cfg _ _ _ _ _ _ HI).
      congruence. }
    split.
    { exists (slid1 + ls_blockstart (d_ls s1)).
      split; [exact HTl1|].
      pose proof (wi_done _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI1)).
      pose proof (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI1)).
      pose proof (dsinvh_bble _ _ _ _ _ _ HI1).
      destruct (dsinvh_ma _ _ _ _ _ _ HI1) as [E|E]; lia. }
    split.
    { intros Hlv HSn.
      exact (HSnapl Hlv HSn). }
    split; [exact HEvX1|].
    split; [exact HBsf1|].
    split; [intros Hw; exact (proj2 (HWinL Hw))|].
    intros Hl. pose proof (proj2 (HLitL Hl)) as HLe.
    split; [exact HLe|].
    exact (lit_spanok_all _ _ _ _ _ _ Hg HFor1 HLe).
Qed.

