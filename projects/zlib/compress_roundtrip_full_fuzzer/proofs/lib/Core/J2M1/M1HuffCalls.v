(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1 huff class,           ): the deflate_huff calls of a mid-stream session, on             's S2 walk
   (DhPre / DhStep / DhLoop, invariant DsInvH = DsInv up to ins_h; the fast walk's side facts):
   - [deflate_huff_nf]: the call at Z_NO_FLUSH. One [dh_step] at Z_NO_FLUSH is the top-of-loop need_more exit or
     exactly the Z_FINISH trip (M1Calls' argument for the fast walk), so the loop always ends in need_more;
   - [huff_call_fin]: DhHuff.deflate_huff_finish's walk, but the need_more exit keeps DsInvH and the side facts,
     since the session goes on from there;
   - [deflate_huff_status]: the call leaves [status] as it found it. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.SwLoop Core.SwTail
  Core.ZRTreeState Core.DfArm Core.DfIns Core.DfArm1 Core.DfArm2 Core.DfStep Core.DfLoop Core.DfFast Core.SwTailS
  Core.DhPre Core.DhStep Core.DhLoop Core.DhHuff Core.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Status Core.J2M1.M1SlowNF
  Core.J2M1.M1Calls Core.J2M1.M1Status2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. One trip at Z_NO_FLUSH *)

Lemma dh_body_flush : forall f1 f2 p, dh_body f1 p = dh_body f2 p.
Proof. intros f1 f2 p. reflexivity. Qed.

Lemma dh_body_not_break : forall f p s', dh_body f p <> DsBreak s'.
Proof.
  intros f p s' H. unfold dh_body in H. cbv zeta in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ => destruct m as [[?|] ?]; cbv beta iota in H
  end; discriminate H.
Qed.

Lemma dh_step_nf_eq : forall s, dh_step Z_NO_FLUSH s =
  if dh_need s && dh_need (dh_fill s) then DsRet NeedMore (dh_fill s) else dh_step Z_FINISH s.
Proof.
  intros s. unfold dh_step.
  destruct (dh_need s && dh_need (dh_fill s)); [reflexivity|].
  rewrite (dh_body_flush Z_NO_FLUSH Z_FINISH). reflexivity.
Qed.

Lemma dh_step_fin_break : forall s s', dh_step Z_FINISH s = DsBreak s' ->
  dh_need s && dh_need (dh_fill s) = true.
Proof.
  intros s s' H. unfold dh_step in H.
  destruct (dh_need s && dh_need (dh_fill s)) eqn:E; [reflexivity|].
  exfalso. exact (dh_body_not_break _ _ _ H).
Qed.

Theorem dh_step_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  (exists slid' Ins',
      dh_step Z_NO_FLUSH s = DsRet NeedMore (dh_fill s)
      /\ DsInvH g wrap slid' Ins' toks (dh_fill s)
      /\ DfSide (d_ls (dh_fill s)) /\ BsFloor g (dh_fill s)
      /\ d_ts (dh_fill s) = d_ts s
      /\ zs_out (d_strm (dh_fill s)) = zs_out (d_strm s)
      /\ zs_availout (d_strm (dh_fill s)) = zs_availout (d_strm s)
      /\ (exists nd, zs_done (d_strm (dh_fill s)) = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm (dh_fill s)) ++ zs_in (d_strm (dh_fill s)) = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ slid' + ls_blockstart (d_ls (dh_fill s)) = slid + ls_blockstart (d_ls s))
  \/ (exists s' evs slid' Ins' toks',
      dh_step Z_NO_FLUSH s = DsCont s'
      /\ DsInvH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
      /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall SpanOk evs))
  \/ (exists s' evs slid' Ins' toks',
      dh_step Z_NO_FLUSH s = DsRet NeedMore s'
      /\ DsInvH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
      /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall SpanOk evs)).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  rewrite dh_step_nf_eq.
  destruct (dh_need s && dh_need (dh_fill s)) eqn:Etop.
  - left.
    destruct (dh_fill_pres g wbits hbits wrap slid Ins toks s Hg HI)
      as (slid1 & Ins1 & HI1 & HP1 & Ets1 & Ecfg1 & Ewrap1).
    exists slid1, Ins1.
    split; [reflexivity|]. split; [exact HI1|].
    split.
    { destruct HSide as (Hma & Hpl & Hml). unfold DfSide.
      rewrite (sp_ma _ _ _ _ _ _ _ HP1), (sp_pl _ _ _ _ _ _ _ HP1), (sp_ml _ _ _ _ _ _ _ HP1).
      exact (conj Hma (conj Hpl Hml)). }
    split; [exact (bsfloor_steppres _ _ _ _ _ _ _ HP1 HBsf)|].
    split; [exact Ets1|].
    split; [exact (sp_out _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_avout _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_donex _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_cons _ _ _ _ _ _ _ HP1)|].
    exact (sp_bs _ _ _ _ _ _ _ HP1).
  - right.
    destruct (dh_step_finish g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HB | [HC | HR]].
    + exfalso. destruct HB as (s' & _ & _ & Estep & _).
      rewrite (dh_step_fin_break s s' Estep) in Etop. discriminate Etop.
    + left. destruct HC as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HF & HL & HCh & Hdnx & Hcons
                            & HT & Havo' & _ & HSnap & _ & HBsf' & HWin & HLit).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]).
      intros Hl. destruct (HLit Hl) as (Hl' & HLe).
      split; [exact Hl' | exact (lit_spanok_all _ _ _ _ _ _ Hg HF HLe)].
    + right. destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HF & HL & HCh & Hdnx & Hcons
                             & HT & Havo' & HSnap & _ & HBsf' & HWin & HLit).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]).
      intros Hl. destruct (HLit Hl) as (Hl' & HLe).
      split; [exact Hl' | exact (lit_spanok_all _ _ _ _ _ _ Hg HF HLe)].
Qed.

(** ** 2. The loop and the call at Z_NO_FLUSH: need_more, always *)

Theorem dh_loop_nf : forall fuel g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    dh_loop fuel Z_NO_FLUSH s = (Some NeedMore, s')
    /\ DsInvH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
    /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall SpanOk evs).
Proof.
  induction fuel as [|f IH]; intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  - exists s, [], slid, Ins, toks. cbn [dh_loop].
    split; [reflexivity|]. split; [exact HI|]. split; [exact HSide|]. split; [exact HBsf|].
    split; [constructor|]. split; [constructor|].
    split; [cbn [EvChain]; repeat split; reflexivity|].
    split; [exists []; rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. split; [cbn [EvTile]; reflexivity|]. split; [exact Havo|].
    split; [intros _ HS; split; [exact HS | constructor]|].
    split; intros Hw; (split; [exact Hw | constructor]).
  - cbn [dh_loop].
    destruct (dh_step_nf g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HT | [HC | HR]].
    + destruct HT as (slid1 & Ins1 & Estep & HI1 & HSide1 & HBsf1 & Ets1 & Eout1 & Eavo1 & Hdnx1 & Hcons1 & Ebs1).
      rewrite Estep.
      exists (dh_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HI1|]. split; [exact HSide1|]. split; [exact HBsf1|].
      split; [constructor|]. split; [constructor|].
      split; [cbn [EvChain]; rewrite Ets1, Eout1, Eavo1; repeat split; reflexivity|].
      split; [exact Hdnx1|]. split; [exact Hcons1|]. split; [cbn [EvTile]; exact Ebs1|].
      split; [rewrite Eavo1; exact Havo|].
      split; [intros _ HS; rewrite Ets1; split; [exact HS | constructor]|].
      split; intros Hw; (split; [exact Hw | constructor]).
    + destruct HC as (s1 & evs1 & slid1 & Ins1 & toks1 & Estep & HI1 & HSide1 & HBsf1 & HFor1 & HLast1 & HCh1
                      & Hdnx1 & Hcons1 & HTl1 & Havo1 & HTI1 & HWin1 & HLit1).
      rewrite Estep.
      destruct (IH g wbits hbits wrap slid1 Ins1 toks1 s1 Hg HI1 HBsf1 HSide1 Havo1)
        as (s' & evs2 & slid' & Ins' & toks' & Erun & HI' & HSide' & HBsf' & HFor2 & HLast2 & HCh2 & Hdnx2 & Hcons2
            & HTl2 & Havo' & HTI2 & HWin2 & HLit2).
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
      split.
      { intros Hw. destruct (HWin1 Hw) as (Hw1 & HE1). destruct (HWin2 Hw1) as (Hw2 & HE2).
        split; [exact Hw2 | apply Forall_app; split; assumption]. }
      intros Hl. destruct (HLit1 Hl) as (Hl1 & HS1). destruct (HLit2 Hl1) as (Hl2 & HS2).
      split; [exact Hl2 | apply Forall_app; split; assumption].
    + destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HSide' & HBsf' & HFor & HLast & HCh & Hdnx
                      & Hcons & HTl & Eavo0 & HTI & HWin & HLit).
      rewrite Estep.
      exists s', evs, slid', Ins', toks'.
      split; [reflexivity|]. split; [exact HI'|]. split; [exact HSide'|]. split; [exact HBsf'|].
      split; [exact HFor|]. split; [exact HLast|].
      split; [exact HCh|]. split; [exact Hdnx|]. split; [exact Hcons|]. split; [exact HTl|].
      split; [rewrite Eavo0; lia|]. split; [exact HTI|]. split; [exact HWin | exact HLit].
Qed.

Theorem deflate_huff_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    deflate_huff Z_NO_FLUSH s = (NeedMore, s')
    /\ DsInvH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
    /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall SpanOk evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  destruct (dh_loop_nf (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo)
    as (s' & evs & slid' & Ins' & toks' & Erun & R).
  exists s', evs, slid', Ins', toks'. unfold deflate_huff. rewrite Erun. split; [reflexivity | exact R].
Qed.

(** ** 3. The call at Z_FINISH *)

Theorem huff_call_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_huff Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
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
                Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
            /\ (Forall LitTok toks -> Forall SpanOk evs))
       \/ (exists slid' Ins' toks',
            bs = NeedMore /\ zs_availout (d_strm s') = 0
            /\ Forall (fun e => fe_last e = 0) evs
            /\ DsInvH g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
            /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall SpanOk evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  pose proof (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI)) as Hla0.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0.
  destruct (dh_loop_finish (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo
              ltac:(unfold ds_fuel; rewrite Nat2Z.inj_add, Z2Nat.id by lia; cbn [Z.of_nat]; lia))
    as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
        & HTl1 & Hout & HSnapl & HEvX1 & HBsf1 & HWinl & HLitl).
  unfold deflate_huff. rewrite Erun.
  destruct Hout as [(Eob & Ela0' & Ein0 & Havo1 & _) | (Eob & Eavo0)].
  - subst ob. cbv iota.
    rewrite (ds_tail_epl_irrelevant Z_FINISH false s1 (proj1 HSide1)).
    pose proof (dsinv_of_dsinvh_short _ _ _ _ _ _ HI1 ltac:(rewrite Ela0'; unfold MIN_MATCH; lia)) as HD1.
    destruct (ds_tail_finish_si false g wbits hbits wrap slid1 Ins1 toks1 s1
                Hg HD1 Ela0' Havo1)
      as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf & Hcompf & Ednf & Einf & Etif & Havof & FKf
          & FWf & FCf & _ & HSnapt & HTailF & Efs & HWinT).
    assert (HForA : Forall (EvOk g wrap (zs_done (d_strm s'))) (evs1 ++ [ev])).
    { apply Forall_app. split.
      - rewrite Ednf. exact HFor1.
      - constructor; [exact HEvf | apply Forall_nil]. }
    exists bs, s', (evs1 ++ [ev]).
    split; [exact Etail|].
    split; [exact HForA|].
    split; [exact (evchain_app _ _ _ _ _ _ _ _ _ _ _ HCh1 HChf)|].
    assert (Hcons : zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s))
      by (rewrite Ednf, Einf; exact Hcons1).
    split; [exact Hcons|].
    split; [destruct Hdnx1 as (nd1 & E1); exists nd1; rewrite Ednf; exact E1|].
    split; [rewrite FWf; pose proof (dsinvh_wrap _ _ _ _ _ _ HI1); pose proof (dsinvh_wrap _ _ _ _ _ _ HI);
            congruence|].
    split; [rewrite FCf; pose proof (dsinvh_cfg _ _ _ _ _ _ HI1); pose proof (dsinvh_cfg _ _ _ _ _ _ HI);
            congruence|].
    left. exists evs1, ev.
    split; [reflexivity|]. split; [exact HLast1|]. split; [exact Hlastf|].
    split.
    { apply (evtile_app _ _ _ _ _ HTl1). rewrite Ednf.
      replace (zlen (zs_done (d_strm s1))) with (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
      exact HTlf. }
    split; [rewrite Einf; exact Ein0|].
    split; [rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Ela0'|].
    split; [exact FKf|].
    split; [rewrite Etif, Ednf; exact (wi_totin _ _ _ _ (dsinvh_win _ _ _ _ _ _ HI1))|].
    split; [exact Hbs|].
    split.
    { intros Hlv HSn.
      destruct (HSnapl Hlv HSn) as (HS1 & HF1). destruct (HSnapt Hlv HS1) as (_ & HFe).
      apply Forall_app. split; [exact HF1 | constructor; [exact HFe | apply Forall_nil]]. }
    split.
    { intros Hw. destruct (HWinl Hw) as (Hw1 & HE1).
      apply Forall_app. split; [exact HE1 | constructor; [exact (HWinT Hw1) | apply Forall_nil]]. }
    (* D3 (a) huff (g-residue): the loop's blocks by DhLoop, the tail's by DhHuff.tail_ev_lit *)
    intros Hl. destruct (HLitl Hl) as (Hl1 & HL1).
    refine (lit_spanok_all _ _ _ _ _ _ Hg HForA _).
    apply Forall_app. split; [exact HL1|].
    constructor; [exact (tail_ev_lit _ _ _ _ _ _ _ _ _ _ Hg HD1 HEvf Efs Hl1) | apply Forall_nil].
  - subst ob. cbv iota.
    exists NeedMore, s1, evs1.
    split; [reflexivity|]. split; [exact HFor1|]. split; [exact HCh1|]. split; [exact Hcons1|].
    split; [exact Hdnx1|].
    split; [pose proof (dsinvh_wrap _ _ _ _ _ _ HI1); pose proof (dsinvh_wrap _ _ _ _ _ _ HI); congruence|].
    split; [pose proof (dsinvh_cfg _ _ _ _ _ _ HI1); pose proof (dsinvh_cfg _ _ _ _ _ _ HI); congruence|].
    right. exists slid1, Ins1, toks1.
    split; [reflexivity|]. split; [exact Eavo0|]. split; [exact HLast1|]. split; [exact HI1|].
    split; [exact HSide1|]. split; [exact HBsf1|].
    split; [exact HTl1|]. split; [exact HSnapl|]. split; [exact HWinl|].
    intros Hl. destruct (HLitl Hl) as (Hl1 & HLe).
    split; [exact Hl1 | exact (lit_spanok_all _ _ _ _ _ _ Hg HFor1 HLe)].
Qed.

(** ** 4. Status *)

Lemma dh_fill_status : forall s, d_status (dh_fill s) = d_status s.
Proof. intros s. unfold dh_fill, fill_if. destruct (dh_need s); reflexivity. Qed.

Lemma dh_body_status : forall f p, d_status (st_of (dh_body f p)) = d_status p.
Proof.
  intros f p. unfold dh_body. cbv zeta.
  destruct (fst _).
  - destruct (flush_block 0 _) as [[b|] s4] eqn:E; cbn [st_of];
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; st_close2.
  - cbn [st_of]. st_close2.
Qed.

Lemma dh_step_status : forall f s, d_status (st_of (dh_step f s)) = d_status s.
Proof.
  intros f s. unfold dh_step.
  destruct (_ && _).
  - destruct (Z.eqb f Z_NO_FLUSH); cbn [st_of]; apply dh_fill_status.
  - rewrite <- (dh_fill_status s). apply dh_body_status.
Qed.

Lemma dh_loop_status : forall fuel f s ob s', dh_loop fuel f s = (ob, s') -> d_status s' = d_status s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [dh_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (dh_step_status f s) as Hs.
    destruct (dh_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma deflate_huff_status : forall f s bs s', deflate_huff f s = (bs, s') -> d_status s' = d_status s.
Proof.
  intros f s bs s' H. unfold deflate_huff in H.
  destruct (dh_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (dh_loop_status _ _ _ _ _ E).
  - rewrite (ds_tail_status _ _ _ _ _ _ H). exact (dh_loop_status _ _ _ _ _ E).
Qed.
