(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): the compression-function calls of a mid-stream session, class SF0.
   - [slow_call_fin]: SwSlow.deflate_slow_finish's walk, but the need_more exit (avail_out spent at a mid-loop flush)
     keeps DsInv and the side invariant, since the session goes on from there;
   - [deflate_fast_nf]: the fast call at Z_NO_FLUSH (M1SlowNF's argument on DfStep's trip);
   - [fast_call_fin]: DfFast.deflate_fast_finish's walk with the same need_more exit as [slow_call_fin].
   The final-block exit also reports [lookahead = 0] ([ds_tail_fin_la]), which the next call's dispatch test reads. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwArm2 Core.SwArm3 Core.SwArm1a Core.SwArm1b
  Core.SwDrain Core.SwStep Core.SwLoop Core.SwTail Core.ZRTreeState Core.ZREvSnap Core.DfArm Core.DfIns Core.DfArm1
  Core.DfArm2 Core.DfStep Core.DfLoop Core.DfFast Core.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1SlowNF.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The tail keeps the lookahead *)

Lemma ds_tail_fin_la : forall e i s bs s', ds_tail Z_FINISH e i s = (bs, s') ->
  ls_lookahead (d_ls s') = ls_lookahead (d_ls s).
Proof.
  intros e i s bs s' H. unfold ds_tail, flush_block in H. cbv zeta in H.
  change (Z.eqb Z_FINISH Z_FINISH) with true in H. cbv iota in H.
  match type of H with context [if Z.eqb ?a 0 then _ else _] => destruct (Z.eqb a 0) end;
    cbv beta iota in H; injection H as _ <-;
    unfold flush_block_only; cbv zeta; rewrite (proj1 (flush_pending_frame _));
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(** ** 2. The slow call at Z_FINISH *)

Theorem slow_call_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_slow Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
    (* D3 (a) (mmap-port) *)
    /\ Forall SpanOk evs
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0 /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0
            /\ CkInv wrap (d_strm s') /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) )
            /\ (0 < dg_level g -> ZRSideInv g toks s -> Forall (EvSnapOk g) evs))
       \/ (exists slid' Ins' toks',
            bs = NeedMore /\ zs_availout (d_strm s') = 0
            /\ Forall (fun e => fe_last e = 0) evs
            /\ DsInv g wrap slid' Ins' toks' s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> ZRSideInv g toks s -> ZRSideInv g toks' s' /\ Forall (EvSnapOk g) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Havo.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hla0.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0.
  destruct (ds_loop_finish_s (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI Havo
              ltac:(unfold ds_fuel; rewrite Nat2Z.inj_add, Z2Nat.id by lia; cbn [Z.of_nat]; lia))
    as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1 & HTl1
        & Hout & HTIl & HSpl).
  unfold deflate_slow. rewrite Erun.
  destruct Hout as [(Eob & Ela0 & Ein0 & Havo1 & Hent1) | (Eob & Eavo0)].
  - subst ob. cbv iota.
    destruct (ds_tail_finish g wbits hbits wrap slid1 Ins1 toks1 s1 Hg HI1 Ela0 Havo1)
      as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf & Hcompf & Ednf & Einf & Etif & Havof & FKf
          & FWf & FCf & HTIt & _ & HTailF).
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
    split; [rewrite FWf; pose proof (di_wrap _ _ _ _ _ _ HI1); pose proof (di_wrap _ _ _ _ _ _ HI); congruence|].
    split; [rewrite FCf; pose proof (di_cfg _ _ _ _ _ _ HI1); pose proof (di_cfg _ _ _ _ _ _ HI); congruence|].
    split.
    { (* D3 (a) (mmap-port): the loop's events, then the tail block (in the window, ends at the break) *)
      apply Forall_app. split; [exact (spanok_all _ _ _ _ Hg HSpl)|].
      constructor; [|apply Forall_nil].
      destruct HTailF as ((Ebsev & _) & _). cbn [EvTile] in HTlf. destruct HTlf as (Etfs & Etfe).
      unfold SpanOk. intros Hpos. rewrite Ebsev in Hpos. pose proof (g2_u16 _ _ _ Hg).
      unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hent1. lia. }
    left. exists evs1, ev.
    split; [reflexivity|]. split; [exact HLast1|]. split; [exact Hlastf|].
    split.
    { apply (evtile_app _ _ _ _ _ HTl1). rewrite Ednf.
      replace (zlen (zs_done (d_strm s1))) with (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
      exact HTlf. }
    split; [rewrite Einf; exact Ein0|].
    split; [rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Ela0|].
    split; [exact FKf|].
    split; [rewrite Etif, Ednf; exact (wi_totin _ _ _ _ (di_win _ _ _ _ _ _ HI1))|].
    split; [exact Hbs|].
    intros Hlv HTI.
    destruct (HTIl Hlv HTI) as (HT1 & HF1). destruct (HTIt Hlv HT1) as (_ & HFe).
    apply Forall_app. split; [exact HF1 | constructor; [exact HFe | apply Forall_nil]].
  - subst ob. cbv iota.
    exists NeedMore, s1, evs1.
    split; [reflexivity|]. split; [exact HFor1|]. split; [exact HCh1|]. split; [exact Hcons1|].
    split; [exact Hdnx1|].
    split; [pose proof (di_wrap _ _ _ _ _ _ HI1); pose proof (di_wrap _ _ _ _ _ _ HI); congruence|].
    split; [pose proof (di_cfg _ _ _ _ _ _ HI1); pose proof (di_cfg _ _ _ _ _ _ HI); congruence|].
    split; [exact (spanok_all _ _ _ _ Hg HSpl)|].
    right. exists slid1, Ins1, toks1.
    split; [reflexivity|]. split; [exact Eavo0|]. split; [exact HLast1|]. split; [exact HI1|].
    split; [exact HTl1 | exact HTIl].
Qed.

(** ** 3. The fast call at Z_NO_FLUSH *)

Lemma df_body_flush : forall f1 f2 p, df_body f1 p = df_body f2 p.
Proof. intros f1 f2 p. reflexivity. Qed.

Lemma df_body_not_break : forall f p s', df_body f p <> DsBreak s'.
Proof.
  intros f p s' H. unfold df_body in H. cbv zeta in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ => destruct m as [[?|] ?]; cbv beta iota in H
  end; discriminate H.
Qed.

Lemma df_step_nf_eq : forall s, df_step Z_NO_FLUSH s =
  if ds_need s && ds_need (ds_fill s) then DsRet NeedMore (ds_fill s) else df_step Z_FINISH s.
Proof.
  intros s. unfold df_step.
  change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_FINISH Z_NO_FLUSH) with false.
  rewrite andb_true_r, andb_false_r.
  destruct (ds_need s && ds_need (ds_fill s)); [reflexivity|].
  cbv iota. rewrite (df_body_flush Z_NO_FLUSH Z_FINISH). reflexivity.
Qed.

Lemma df_step_fin_break : forall s s', df_step Z_FINISH s = DsBreak s' ->
  ds_need s && ds_need (ds_fill s) = true.
Proof.
  intros s s' H. unfold df_step in H.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in H. rewrite andb_false_r in H. cbv iota in H.
  destruct (ds_need s && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E2.
    rewrite E1. cbn [andb]. unfold ds_need. rewrite E2. reflexivity.
  - exfalso. exact (df_body_not_break _ _ _ H).
Qed.

Theorem df_step_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  (exists slid' Ins',
      df_step Z_NO_FLUSH s = DsRet NeedMore (ds_fill s)
      /\ DsInv g wrap slid' Ins' toks (ds_fill s)
      /\ DfSide (d_ls (ds_fill s)) /\ BsFloor g (ds_fill s)
      /\ d_ts (ds_fill s) = d_ts s
      /\ zs_out (d_strm (ds_fill s)) = zs_out (d_strm s)
      /\ zs_availout (d_strm (ds_fill s)) = zs_availout (d_strm s)
      /\ (exists nd, zs_done (d_strm (ds_fill s)) = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm (ds_fill s)) ++ zs_in (d_strm (ds_fill s)) = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ slid' + ls_blockstart (d_ls (ds_fill s)) = slid + ls_blockstart (d_ls s))
  \/ (exists s' evs slid' Ins' toks',
      df_step Z_NO_FLUSH s = DsCont s'
      /\ DsInv g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
      df_step Z_NO_FLUSH s = DsRet NeedMore s'
      /\ DsInv g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
  rewrite df_step_nf_eq.
  destruct (ds_need s && ds_need (ds_fill s)) eqn:Etop.
  - left.
    destruct (dsinv_fill g wbits hbits wrap slid Ins toks s Hg HI)
      as (slid1 & Ins1 & HI1 & HP1 & Ets1 & Estat1 & Ecfg1 & Ewrap1).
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
    destruct (df_step_finish g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HB | [HC | HR]].
    + exfalso. destruct HB as (s' & _ & _ & Estep & _).
      rewrite (df_step_fin_break s s' Estep) in Etop. discriminate Etop.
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

Theorem df_loop_nf : forall fuel g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    df_loop fuel Z_NO_FLUSH s = (Some NeedMore, s')
    /\ DsInv g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
  - exists s, [], slid, Ins, toks. cbn [df_loop].
    split; [reflexivity|]. split; [exact HI|]. split; [exact HSide|]. split; [exact HBsf|].
    split; [constructor|]. split; [constructor|].
    split; [cbn [EvChain]; repeat split; reflexivity|].
    split; [exists []; rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. split; [cbn [EvTile]; reflexivity|]. split; [exact Havo|].
    split; [intros _ HS; split; [exact HS | constructor]|].
    split; [intros Hw; split; [exact Hw | constructor] | intros _; constructor].
  - cbn [df_loop].
    destruct (df_step_nf g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo) as [HT | [HC | HR]].
    + destruct HT as (slid1 & Ins1 & Estep & HI1 & HSide1 & HBsf1 & Ets1 & Eout1 & Eavo1 & Hdnx1 & Hcons1 & Ebs1).
      rewrite Estep.
      exists (ds_fill s), [], slid1, Ins1, toks.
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

Theorem deflate_fast_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    deflate_fast Z_NO_FLUSH s = (NeedMore, s')
    /\ DsInv g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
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
  destruct (df_loop_nf (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo)
    as (s' & evs & slid' & Ins' & toks' & Erun & R).
  exists s', evs, slid', Ins', toks'. unfold deflate_fast. rewrite Erun. split; [reflexivity | exact R].
Qed.

(** ** 4. The fast call at Z_FINISH *)

Theorem fast_call_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_fast Z_FINISH s = (bs, s')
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
            /\ DsInv g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hla0.
  pose proof (zlen_nonneg (zs_in (d_strm s))) as Hin0.
  destruct (df_loop_finish (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI HBsf HSide Havo
              ltac:(unfold ds_fuel; rewrite Nat2Z.inj_add, Z2Nat.id by lia; cbn [Z.of_nat]; lia))
    as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
        & HTl1 & Hout & HSnapl & HEvX1 & HBsf1 & HWinl).
  unfold deflate_fast. rewrite Erun.
  destruct Hout as [(Eob & Ela0' & Ein0 & Havo1 & Hent1) | (Eob & Eavo0)].
  - subst ob. cbv iota.
    rewrite (ds_tail_epl_irrelevant Z_FINISH true s1 (proj1 HSide1)).
    destruct (ds_tail_finish g wbits hbits wrap slid1 Ins1 toks1 s1 Hg HI1 Ela0' Havo1)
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
    split; [rewrite FWf; pose proof (di_wrap _ _ _ _ _ _ HI1); pose proof (di_wrap _ _ _ _ _ _ HI); congruence|].
    split; [rewrite FCf; pose proof (di_cfg _ _ _ _ _ _ HI1); pose proof (di_cfg _ _ _ _ _ _ HI); congruence|].
    split.
    { (* D3 (a) (mmap-port): the loop's events (DfLoop's per-event clause), then the tail block *)
      intros Hlv. apply Forall_app. split.
      - apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX1 Hlv)].
        intros e He. exact (proj2 (proj2 He)).
      - constructor; [|apply Forall_nil].
        destruct HTailF as (Ebsev & _). cbn [EvTile] in HTlf. destruct HTlf as (Etfs & Etfe).
        unfold SpanOk. intros Hpos. rewrite Ebsev in Hpos. pose proof (g2_u16 _ _ _ Hg).
        unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hent1. lia. }
    left. exists evs1, ev.
    split; [reflexivity|]. split; [exact HLast1|]. split; [exact Hlastf|].
    split.
    { apply (evtile_app _ _ _ _ _ HTl1). rewrite Ednf.
      replace (zlen (zs_done (d_strm s1))) with (slid1 + ls_strstart (d_ls s1)) by exact Hcompf.
      exact HTlf. }
    split; [rewrite Einf; exact Ein0|].
    split; [rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Ela0'|].
    split; [exact FKf|].
    split; [rewrite Etif, Ednf; exact (wi_totin _ _ _ _ (di_win _ _ _ _ _ _ HI1))|].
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
    split; [pose proof (di_wrap _ _ _ _ _ _ HI1); pose proof (di_wrap _ _ _ _ _ _ HI); congruence|].
    split; [pose proof (di_cfg _ _ _ _ _ _ HI1); pose proof (di_cfg _ _ _ _ _ _ HI); congruence|].
    split.
    { intros Hlv. apply (spanok_all _ _ _ _ Hg). eapply Forall_impl; [|exact (HEvX1 Hlv)].
      intros e He. exact (proj2 (proj2 He)). }
    right. exists slid1, Ins1, toks1.
    split; [reflexivity|]. split; [exact Eavo0|]. split; [exact HLast1|]. split; [exact HI1|].
    split; [exact HSide1|]. split; [exact HBsf1|].
    split; [exact HTl1|]. split; [exact HSnapl | exact HWinl].
Qed.
