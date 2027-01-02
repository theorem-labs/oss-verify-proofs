(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1 rle class,           ): the deflate_rle calls of a mid-stream session, on             's S3 walk
   (DrPre / DrFill / DrStep / DrLoop, invariant DsInvR = DsInv up to ins_h and match_start; the fast walk's side
   facts). M1HuffCalls' three results for the rle walk:
   - [deflate_rle_nf]: the call at Z_NO_FLUSH ends in need_more;
   - [rle_call_fin]: DrRle.deflate_rle_finish's walk, the need_more exit keeping DsInvR and the side facts;
   - [deflate_rle_status]: the call leaves [status] as it found it. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.SwLoop Core.SwTail
  Core.ZRTreeState Core.DfArm Core.DfIns Core.DfArm1 Core.DfArm2 Core.DfStep Core.DfLoop Core.DfFast Core.SwTailS
  Core.DhPre Core.DrFill Core.DrPre Core.DrStep Core.DrLoop Core.DrRle Core.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Status Core.J2M1.M1SlowNF
  Core.J2M1.M1Calls Core.J2M1.M1Status2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 0. DsInvR's projections that do not read ins_h / match_start *)

Lemma dsinvr_win' : forall g wrap slid Ins toks s,
  DsInvR g wrap slid Ins toks s -> WinInv g slid (d_ls s) (d_strm s).
Proof. exact dsinvr_win. Qed.

(** ** 1. The fill at the top of a trip *)

Lemma dr_fill_pres : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInvR g wrap slid Ins toks s -> BsFloor g s -> DfSide (d_ls s) ->
  exists slid1 Ins1,
    DsInvR g wrap slid1 Ins1 toks (dr_fill s)
    /\ DfSide (d_ls (dr_fill s)) /\ BsFloor g (dr_fill s)
    /\ d_ts (dr_fill s) = d_ts s
    /\ zs_out (d_strm (dr_fill s)) = zs_out (d_strm s)
    /\ zs_availout (d_strm (dr_fill s)) = zs_availout (d_strm s)
    /\ (exists nd, zs_done (d_strm (dr_fill s)) = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm (dr_fill s)) ++ zs_in (d_strm (dr_fill s)) = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ slid1 + ls_blockstart (d_ls (dr_fill s)) = slid + ls_blockstart (d_ls s).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (h & m & HI0) HBsf HSide.
  assert (Hmd : 1 <= dg_max_dist g) by (destruct (g2_geom _ _ _ Hg) as [Elo _ Emd]; lia).
  destruct (dsinvr_fill_if (dr_need s) g wbits hbits wrap slid Ins toks s h m Hg ltac:(lia) HI0)
    as (slid1 & Ins1 & h1 & m1 & HIa & HP1 & Ets1 & Ecfg1 & Ewrap1).
  change (fill_if (dr_need s) s) with (dr_fill s) in *.
  pose proof (sp_ma _ _ _ _ _ _ _ HP1) as Ema1.
  pose proof (sp_pl _ _ _ _ _ _ _ HP1) as Epl1.
  pose proof (sp_ml _ _ _ _ _ _ _ HP1) as Eml1.
  pose proof (sp_bs _ _ _ _ _ _ _ HP1) as Ebs1.
  pose proof (bsfloor_steppres _ _ _ _ _ _ _ HP1 HBsf) as HBsf1.
  cbn [rset setL_matchstart setL_insh ls_matchavail ls_prevlen ls_matchlen ls_blockstart ls_strstart]
    in Ema1, Epl1, Eml1, Ebs1, HBsf1.
  exists slid1, Ins1.
  split; [exists h1, m1; exact HIa|].
  split.
  { destruct HSide as (Hma & Hpl & Hml). unfold DfSide. rewrite Ema1, Epl1, Eml1.
    exact (conj Hma (conj Hpl Hml)). }
  split; [exact HBsf1|].
  split; [exact Ets1|].
  split; [exact (sp_out _ _ _ _ _ _ _ HP1)|].
  split; [exact (sp_avout _ _ _ _ _ _ _ HP1)|].
  split; [exact (sp_donex _ _ _ _ _ _ _ HP1)|].
  split; [exact (sp_cons _ _ _ _ _ _ _ HP1)|].
  exact Ebs1.
Qed.

(** ** 2. One trip at Z_NO_FLUSH *)

Lemma dr_body_flush : forall f1 f2 p, dr_body f1 p = dr_body f2 p.
Proof. intros f1 f2 p. reflexivity. Qed.

Lemma dr_body_not_break : forall f p s', dr_body f p <> DsBreak s'.
Proof.
  intros f p s' H. unfold dr_body in H. cbv zeta in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ => destruct m as [[?|] ?]; cbv beta iota in H
  end; discriminate H.
Qed.

Lemma dr_step_nf_eq : forall s, dr_step Z_NO_FLUSH s =
  if dr_need s && dr_need (dr_fill s) then DsRet NeedMore (dr_fill s) else dr_step Z_FINISH s.
Proof.
  intros s. unfold dr_step.
  change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_FINISH Z_NO_FLUSH) with false.
  rewrite andb_true_r, andb_false_r.
  destruct (dr_need s && dr_need (dr_fill s)); [reflexivity|].
  cbv iota. rewrite (dr_body_flush Z_NO_FLUSH Z_FINISH). reflexivity.
Qed.

Lemma dr_step_fin_break : forall s s', dr_step Z_FINISH s = DsBreak s' ->
  dr_need s && dr_need (dr_fill s) = true.
Proof.
  intros s s' H. unfold dr_step in H.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in H. rewrite andb_false_r in H. cbv iota in H.
  destruct (dr_need s && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E2.
    rewrite E1. cbn [andb]. unfold dr_need at 1. rewrite E2. reflexivity.
  - exfalso. exact (dr_body_not_break _ _ _ H).
Qed.

Theorem dr_step_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  (exists slid' Ins',
      dr_step Z_NO_FLUSH s = DsRet NeedMore (dr_fill s)
      /\ DsInvR g wrap slid' Ins' toks (dr_fill s)
      /\ DfSide (d_ls (dr_fill s)) /\ BsFloor g (dr_fill s)
      /\ d_ts (dr_fill s) = d_ts s
      /\ zs_out (d_strm (dr_fill s)) = zs_out (d_strm s)
      /\ zs_availout (d_strm (dr_fill s)) = zs_availout (d_strm s)
      /\ (exists nd, zs_done (d_strm (dr_fill s)) = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm (dr_fill s)) ++ zs_in (d_strm (dr_fill s)) = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ slid' + ls_blockstart (d_ls (dr_fill s)) = slid + ls_blockstart (d_ls s))
  \/ (exists s' evs slid' Ins' toks',
      dr_step Z_NO_FLUSH s = DsCont s'
      /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
      /\ 0 <= zs_availout (d_strm s')
      /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
      (* D3 (a) (mmap-port) *)
      /\ (0 < dg_level g -> Forall SpanOk evs))
  \/ (exists s' evs slid' Ins' toks',
      dr_step Z_NO_FLUSH s = DsRet NeedMore s'
      /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
      /\ zs_availout (d_strm s') = 0
      /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
      (* D3 (a) (mmap-port) *)
      /\ (0 < dg_level g -> Forall SpanOk evs)).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  rewrite dr_step_nf_eq.
  destruct (dr_need s && dr_need (dr_fill s)) eqn:Etop.
  - left.
    destruct (dr_fill_pres g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide)
      as (slid1 & Ins1 & HI1 & HSide1 & HBsf1 & Ets1 & Eout1 & Eavo1 & Hdnx1 & Hcons1 & Ebs1).
    exists slid1, Ins1.
    split; [reflexivity|]. split; [exact HI1|]. split; [exact HSide1|]. split; [exact HBsf1|].
    split; [exact Ets1|]. split; [exact Eout1|]. split; [exact Eavo1|].
    split; [exact Hdnx1|]. split; [exact Hcons1|]. exact Ebs1.
  - right.
    destruct (dr_step_finish g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HB | [HC | HR]].
    + exfalso. destruct HB as (s' & _ & _ & Estep & _).
      rewrite (dr_step_fin_break s s' Estep) in Etop. discriminate Etop.
    + left. destruct HC as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HF & HL & HCh & Hdnx & Hcons
                            & HT & Havo' & _ & HSnap & HEvX & HBsf' & HWin).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]).
      intros Hlv. apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX Hlv)].
      intros e He. exact (proj2 (proj2 He)).
    + right. destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HF & HL & HCh & Hdnx & Hcons
                             & HT & Havo' & HSnap & HEvX & HBsf' & HWin).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]).
      intros Hlv. apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX Hlv)].
      intros e He. exact (proj2 (proj2 He)).
Qed.

(** ** 3. The loop and the call at Z_NO_FLUSH: need_more, always *)

Theorem dr_loop_nf : forall fuel g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    dr_loop fuel Z_NO_FLUSH s = (Some NeedMore, s')
    /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (WinOkTok (dg_max_dist g)) toks'
        /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
    (* D3 (a) (mmap-port) *)
    /\ (0 < dg_level g -> Forall SpanOk evs).
Proof.
  induction fuel as [|f IH]; intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  - exists s, [], slid, Ins, toks. cbn [dr_loop].
    split; [reflexivity|]. split; [exact HI|]. split; [exact HSide|]. split; [exact HBsf|].
    split; [constructor|]. split; [constructor|].
    split; [cbn [EvChain]; repeat split; reflexivity|].
    split; [exists []; rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. split; [cbn [EvTile]; reflexivity|]. split; [exact Havo|].
    split; [intros _ HS; split; [exact HS | constructor]|].
    split; [intros Hw; split; [exact Hw | constructor] | intros _; constructor].
  - cbn [dr_loop].
    destruct (dr_step_nf g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HT | [HC | HR]].
    + destruct HT as (slid1 & Ins1 & Estep & HI1 & HSide1 & HBsf1 & Ets1 & Eout1 & Eavo1 & Hdnx1 & Hcons1 & Ebs1).
      rewrite Estep.
      exists (dr_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HI1|]. split; [exact HSide1|]. split; [exact HBsf1|].
      split; [constructor|]. split; [constructor|].
      split; [cbn [EvChain]; rewrite Ets1, Eout1, Eavo1; repeat split; reflexivity|].
      split; [exact Hdnx1|]. split; [exact Hcons1|]. split; [cbn [EvTile]; exact Ebs1|].
      split; [rewrite Eavo1; exact Havo|].
      split; [intros _ HS; rewrite Ets1; split; [exact HS | constructor]|].
      split; [intros Hw; split; [exact Hw | constructor] | intros _; constructor].
    + destruct HC as (s1 & evs1 & slid1 & Ins1 & toks1 & Estep & HI1 & HSide1 & HBsf1 & HFor1 & HLast1 & HCh1
                      & Hdnx1 & Hcons1 & HTl1 & Havo1 & HTI1 & HWin1 & HSp1).
      rewrite Estep.
      destruct (IH g wbits hbits wrap slid1 Ins1 toks1 s1 Hg HI1 HBsf1 HSide1 Havo1)
        as (s' & evs2 & slid' & Ins' & toks' & Erun & HI' & HSide' & HBsf' & HFor2 & HLast2 & HCh2 & Hdnx2 & Hcons2
            & HTl2 & Havo' & HTI2 & HWin2 & HSp2).
      exists s', (evs1 ++ evs2), slid', Ins', toks'.
      split; [exact Erun|]. split; [exact HI'|]. split; [exact HSide'|]. split; [exact HBsf'|].
      split.
      { apply Forall_app. split; [|exact HFor2].
        destruct Hdnx2 as (nd2 & Ednx2). rewrite Ednx2.
        eapply Forall_impl; [|exact HFor1]. intros ev HE. apply evok_append. exact HE. }
      split; [apply Forall_app; split; assumption|].
      split; [exact (evchain_app _ _ _ _ _ _ _ _ _ _ _ HCh1 HCh2)|].
      split.
      { destruct Hdnx1 as (nd1 & E1). destruct Hdnx2 as (nd2 & E2).
        exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity. }
      split; [rewrite Hcons2; exact Hcons1|].
      split; [exact (evtile_app _ _ _ _ _ HTl1 HTl2)|].
      split; [exact Havo'|].
      split.
      { intros Hlv HS.
        destruct (HTI1 Hlv HS) as (HS1 & HF1). destruct (HTI2 Hlv HS1) as (HS2 & HF2).
        split; [exact HS2 | apply Forall_app; split; assumption]. }
      split; [|intros Hlv; apply Forall_app; split; [exact (HSp1 Hlv) | exact (HSp2 Hlv)]].
      intros Hw. destruct (HWin1 Hw) as (Hw1 & HE1). destruct (HWin2 Hw1) as (Hw2 & HE2).
      split; [exact Hw2 | apply Forall_app; split; assumption].
    + destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HBsf' & HFor & HLast & HCh & Hdnx
                      & Hcons & HTl & Eavo0 & HTI & HWin & HSpR).
      rewrite Estep.
      exists s', evs, slid', Ins', toks'.
      split; [reflexivity|]. split; [exact HI'|]. split; [exact HSide'|]. split; [exact HBsf'|].
      split; [exact HFor|]. split; [exact HLast|].
      split; [exact HCh|]. split; [exact Hdnx|]. split; [exact Hcons|]. split; [exact HTl|].
      split; [rewrite Eavo0; lia|]. split; [exact HTI|]. split; [exact HWin | exact HSpR].
Qed.

Theorem deflate_rle_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    deflate_rle Z_NO_FLUSH s = (NeedMore, s')
    /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (WinOkTok (dg_max_dist g)) toks'
        /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
    (* D3 (a) (mmap-port) *)
    /\ (0 < dg_level g -> Forall SpanOk evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  destruct (dr_loop_nf (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo)
    as (s' & evs & slid' & Ins' & toks' & Erun & R).
  exists s', evs, slid', Ins', toks'. unfold deflate_rle. rewrite Erun. split; [reflexivity | exact R].
Qed.

(** ** 4. The call at Z_FINISH *)

Theorem rle_call_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_rle Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
    (* D3 (a) (mmap-port) *)
    /\ (0 < dg_level g -> Forall SpanOk evs)
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0 /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0
            /\ CkInv wrap (d_strm s') /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) )
            /\ (0 < dg_level g -> DfSnap (d_ts s) -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs))
       \/ (exists slid' Ins' toks',
            bs = NeedMore /\ zs_availout (d_strm s') = 0
            /\ Forall (fun e => fe_last e = 0) evs
            /\ DsInvR g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  pose proof (wi_la _ _ _ _ (dsinvr_win _ _ _ _ _ _ HI)) as Hla0.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0.
  destruct (dr_loop_finish (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo
              ltac:(unfold ds_fuel; rewrite Nat2Z.inj_add, Z2Nat.id by lia; cbn [Z.of_nat]; lia))
    as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
        & HTl1 & Hout & HSnapl & HEvX1 & HBsf1 & HWinl).
  unfold deflate_rle. rewrite Erun.
  destruct Hout as [(Eob & Ela0' & Ein0 & Havo1 & Hent1) | (Eob & Eavo0)].
  - subst ob. cbv iota.
    rewrite (ds_tail_epl_irrelevant Z_FINISH false s1 (proj1 HSide1)).
    destruct (ds_tail_finish_si false g wbits hbits wrap slid1 Ins1 toks1 s1
                Hg (dsinv_of_dsinvr_short _ _ _ _ _ _ HI1 ltac:(rewrite Ela0'; unfold MIN_MATCH; lia)
                   ltac:(exact (proj2 (proj2 HSide1)))) Ela0' Havo1)
      as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf & Hcompf & Ednf & Einf & Etif & Havof & FKf
          & FWf & FCf & _ & HSnapt & HTailF & _ & HWinT).
    exists bs, s', (evs1 ++ [ev]).
    split; [exact Etail|].
    split.
    { apply Forall_app. split.
      - rewrite Ednf. exact HFor1.
      - constructor; [exact HEvf | apply Forall_nil]. }
    split; [exact (evchain_app _ _ _ _ _ _ _ _ _ _ _ HCh1 HChf)|].
    assert (Hcons : zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s))
      by (rewrite Ednf, Einf; exact Hcons1).
    split; [exact Hcons|].
    split; [destruct Hdnx1 as (nd1 & E1); exists nd1; rewrite Ednf; exact E1|].
    split; [rewrite FWf; pose proof (dsinvr_wrap _ _ _ _ _ _ HI1); pose proof (dsinvr_wrap _ _ _ _ _ _ HI);
            congruence|].
    split; [rewrite FCf; pose proof (dsinvr_cfg _ _ _ _ _ _ HI1); pose proof (dsinvr_cfg _ _ _ _ _ _ HI);
            congruence|].
    split.
    { (* D3 (a) (mmap-port): the loop's events (DrLoop's per-event clause), then the tail block *)
      intros Hlv. apply Forall_app. split.
      - apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX1 Hlv)].
        intros e He. exact (proj2 (proj2 He)).
      - constructor; [|apply Forall_nil].
        destruct HTailF as (Ebsev & _). cbn [EvTile] in HTlf. destruct HTlf as (Etfs & Etfe).
        unfold SpanOk. intros Hpos. rewrite Ebsev in Hpos. pose proof (g2_u16 _ _ _ Hg).
        unfold MAX_MATCH in Hent1. lia. }
    left. exists evs1, ev.
    split; [reflexivity|]. split; [exact HLast1|]. split; [exact Hlastf|].
    split.
    { apply (evtile_app _ _ _ _ _ HTl1). rewrite Ednf.
      replace (zlen (zs_done (d_strm s1))) with (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
      exact HTlf. }
    split; [rewrite Einf; exact Ein0|].
    split; [rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Ela0'|].
    split; [exact FKf|].
    split; [rewrite Etif, Ednf; exact (wi_totin _ _ _ _ (dsinvr_win _ _ _ _ _ _ HI1))|].
    split; [exact Hbs|].
    split.
    { intros Hlv HSn.
      destruct (HSnapl Hlv HSn) as (HS1 & HF1). destruct (HSnapt Hlv HS1) as (_ & HFe).
      apply Forall_app. split; [exact HF1 | constructor; [exact HFe | apply Forall_nil]]. }
    intros Hw. destruct (HWinl Hw) as (Hw1 & HE1).
    apply Forall_app. split; [exact HE1 | constructor; [exact (HWinT Hw1) | apply Forall_nil]].
  - subst ob. cbv iota.
    exists NeedMore, s1, evs1.
    split; [reflexivity|]. split; [exact HFor1|]. split; [exact HCh1|]. split; [exact Hcons1|].
    split; [exact Hdnx1|].
    split; [pose proof (dsinvr_wrap _ _ _ _ _ _ HI1); pose proof (dsinvr_wrap _ _ _ _ _ _ HI); congruence|].
    split; [pose proof (dsinvr_cfg _ _ _ _ _ _ HI1); pose proof (dsinvr_cfg _ _ _ _ _ _ HI); congruence|].
    split.
    { intros Hlv. apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX1 Hlv)].
      intros e He. exact (proj2 (proj2 He)). }
    right. exists slid1, Ins1, toks1.
    split; [reflexivity|]. split; [exact Eavo0|]. split; [exact HLast1|]. split; [exact HI1|].
    split; [exact HSide1|]. split; [exact HBsf1|].
    split; [exact HTl1|]. split; [exact HSnapl | exact HWinl].
Qed.

(** ** 5. Status *)

Lemma dr_fill_status : forall s, d_status (dr_fill s) = d_status s.
Proof. intros s. unfold dr_fill, fill_if. destruct (dr_need s); reflexivity. Qed.

Lemma dr_body_status : forall f p, d_status (st_of (dr_body f p)) = d_status p.
Proof.
  intros f p. unfold dr_body. cbv zeta.
  repeat match goal with
  | |- context [st_of (if ?c then _ else _)] => destruct c
  | |- context [st_of (match flush_block 0 ?x with _ => _ end)] =>
      let E := fresh "E" in
      destruct (flush_block 0 x) as [[?|] ?] eqn:E;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst
  end; cbn [st_of]; st_close2.
Qed.

Lemma dr_step_status : forall f s, d_status (st_of (dr_step f s)) = d_status s.
Proof.
  intros f s. unfold dr_step.
  destruct (_ && _ && _); [cbn [st_of]; apply dr_fill_status|].
  destruct (_ && _); [cbn [st_of]; apply dr_fill_status|].
  rewrite <- (dr_fill_status s). apply dr_body_status.
Qed.

Lemma dr_loop_status : forall fuel f s ob s', dr_loop fuel f s = (ob, s') -> d_status s' = d_status s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [dr_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (dr_step_status f s) as Hs.
    destruct (dr_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma deflate_rle_status : forall f s bs s', deflate_rle f s = (bs, s') -> d_status s' = d_status s.
Proof.
  intros f s bs s' H. unfold deflate_rle in H.
  destruct (dr_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (dr_loop_status _ _ _ _ _ E).
  - rewrite (ds_tail_status _ _ _ _ _ _ H). exact (dr_loop_status _ _ _ _ _ E).
Qed.
