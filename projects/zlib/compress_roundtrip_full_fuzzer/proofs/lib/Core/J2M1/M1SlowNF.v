(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): the slow path at Z_NO_FLUSH, mid-stream. One [ds_step] at Z_NO_FLUSH is either the
   top-of-loop need_more exit (the fill left too little lookahead), or exactly SwStep's Z_FINISH trip, whose BREAK arm
   cannot happen here (it needs the same short lookahead). So SwStep.ds_step_finish does the work, and the loop at
   Z_NO_FLUSH always ends in need_more with the invariant, the events and the ledgers (no measure needed: the fuel-out
   exit is need_more too, at a state the induction already holds).
   r6 (       , M1Session r6): at every strategy, through             's D16 [SwStep.ds_step_finish_s]. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwArm2 Core.SwArm3 Core.SwArm1a Core.SwArm1b
  Core.SwDrain Core.SwStep Core.ZRTreeState Core.ZREvSnap Core.SwLit.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma ds_body_flush : forall f1 f2 p, ds_body f1 p = ds_body f2 p.
Proof. intros f1 f2 p. reflexivity. Qed.

Lemma ds_body_not_break : forall f p s', ds_body f p <> DsBreak s'.
Proof.
  intros f p s' H. unfold ds_body in H. cbv zeta in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ => destruct m as [[?|] ?]; cbv beta iota in H
  end; discriminate H.
Qed.

Lemma ds_step_nf_eq : forall s, ds_step Z_NO_FLUSH s =
  if ds_need s && ds_need (ds_fill s) then DsRet NeedMore (ds_fill s) else ds_step Z_FINISH s.
Proof.
  intros s. unfold ds_step.
  change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_FINISH Z_NO_FLUSH) with false.
  rewrite andb_true_r, andb_false_r.
  destruct (ds_need s && ds_need (ds_fill s)); [reflexivity|].
  cbv iota. rewrite (ds_body_flush Z_NO_FLUSH Z_FINISH). reflexivity.
Qed.

Lemma ds_step_fin_break : forall s s', ds_step Z_FINISH s = DsBreak s' ->
  ds_need s && ds_need (ds_fill s) = true.
Proof.
  intros s s' H. unfold ds_step in H.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in H. rewrite andb_false_r in H. cbv iota in H.
  destruct (ds_need s && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E2.
    rewrite E1. cbn [andb]. unfold ds_need. rewrite E2. reflexivity.
  - exfalso. exact (ds_body_not_break _ _ _ H).
Qed.

(** One trip at Z_NO_FLUSH. *)
Theorem ds_step_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  0 <= zs_availout (d_strm s) ->
  (* TOP: need_more after the fill *)
  (exists slid' Ins',
      ds_step Z_NO_FLUSH s = DsRet NeedMore (ds_fill s)
      /\ DsInv g wrap slid' Ins' toks (ds_fill s)
      /\ d_ts (ds_fill s) = d_ts s
      /\ zs_out (d_strm (ds_fill s)) = zs_out (d_strm s)
      /\ zs_availout (d_strm (ds_fill s)) = zs_availout (d_strm s)
      /\ (exists nd, zs_done (d_strm (ds_fill s)) = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm (ds_fill s)) ++ zs_in (d_strm (ds_fill s))
         = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ slid' + ls_blockstart (d_ls (ds_fill s)) = slid + ls_blockstart (d_ls s)
      /\ (ZRSideInv g toks s -> ZRSideInv g toks (ds_fill s)))
  \/ (* CONT *)
  (exists s' evs slid' Ins' toks',
      ds_step Z_NO_FLUSH s = DsCont s'
      /\ DsInv g wrap slid' Ins' toks' s'
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
      /\ 0 <= zs_availout (d_strm s')
      /\ (0 < dg_level g -> ZRSideInv g toks s -> ZRSideInv g toks' s' /\ Forall (EvSnapOk g) evs)
      (* D3 (a) (mmap-port) *)
      /\ Forall SpanOk evs)
  \/ (* RET: avail_out exhausted at a flush *)
  (exists s' evs slid' Ins' toks',
      ds_step Z_NO_FLUSH s = DsRet NeedMore s'
      /\ DsInv g wrap slid' Ins' toks' s'
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
      /\ zs_availout (d_strm s') = 0
      /\ (0 < dg_level g -> ZRSideInv g toks s -> ZRSideInv g toks' s' /\ Forall (EvSnapOk g) evs)
      (* D3 (a) (mmap-port) *)
      /\ Forall SpanOk evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Havo.
  rewrite ds_step_nf_eq.
  destruct (ds_need s && ds_need (ds_fill s)) eqn:Etop.
  - (* the need_more exit after the fill *)
    left.
    destruct (dsinv_fill g wbits hbits wrap slid Ins toks s Hg HI)
      as (slid1 & Ins1 & HI1 & HP1 & Ets1 & Estat1 & Ecfg1 & Ewrap1).
    exists slid1, Ins1.
    split; [reflexivity|].
    split; [exact HI1|].
    split; [exact Ets1|].
    split; [exact (sp_out _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_avout _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_donex _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_cons _ _ _ _ _ _ _ HP1)|].
    split; [exact (sp_bs _ _ _ _ _ _ _ HP1)|].
    pose proof (sp_ml _ _ _ _ _ _ _ HP1) as Eml1.
    pose proof (sp_sslb _ _ _ _ _ _ _ HP1) as Esslb1.
    pose proof (sp_bs _ _ _ _ _ _ _ HP1) as Ebs1.
    pose proof (sp_ss _ _ _ _ _ _ _ HP1) as Ess1.
    pose proof (sp_ms _ _ _ _ _ _ _ HP1) as Ems1.
    pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI1)) as Hssf0.
    intros (HTI0 & Hol0 & Hsl0 & Hfar0 & Hpend0 & Hsld0 & Hwin0).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + rewrite Ets1. exact HTI0.
    + rewrite Ets1. exact Hol0.
    + rewrite Ets1. exact Hsl0.
    + exact Hfar0.
    + unfold FarPend in *. rewrite Eml1. intros H3. specialize (Hpend0 H3). lia.
    + unfold SldInv in *. intros Hbs.
      destruct Esslb1 as [Ess'|Hmd].
      * assert (Hb0 : ls_blockstart (d_ls s) < 0) by lia.
        specialize (Hsld0 Hb0). lia.
      * lia.
    + exact Hwin0.
  - right.
    destruct (ds_step_finish_s g wbits hbits wrap slid Ins toks s Hg HI Havo) as [HB | [HC | HR]].
    + exfalso. destruct HB as (s' & _ & _ & Estep & _).
      rewrite (ds_step_fin_break s s' Estep) in Etop. discriminate Etop.
    + left. destruct HC as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HF & HL & HCh & Hdnx & Hcons & HT
                            & Havo' & _ & HTI & _ & HSp).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]). exact (spanok_all _ _ _ _ Hg HSp).
    + right. destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HF & HL & HCh & Hdnx & Hcons & HT
                             & Havo' & HTI & _ & HSp).
      exists s', evs, slid', Ins', toks'. repeat (split; [eassumption|]). exact (spanok_all _ _ _ _ Hg HSp).
Qed.

(** The loop at Z_NO_FLUSH: always need_more, with everything a mid-stream state needs. *)
Theorem ds_loop_nf : forall fuel g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    ds_loop fuel Z_NO_FLUSH s = (Some NeedMore, s')
    /\ DsInv g wrap slid' Ins' toks' s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> ZRSideInv g toks s -> ZRSideInv g toks' s' /\ Forall (EvSnapOk g) evs)
    (* D3 (a) (mmap-port) *)
    /\ Forall SpanOk evs.
Proof.
  induction fuel as [|f IH]; intros g wbits hbits wrap slid Ins toks s Hg HI Havo.
  - exists s, [], slid, Ins, toks. cbn [ds_loop].
    split; [reflexivity|]. split; [exact HI|]. split; [constructor|]. split; [constructor|].
    split; [cbn [EvChain]; repeat split; reflexivity|].
    split; [exists []; rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. split; [cbn [EvTile]; reflexivity|]. split; [exact Havo|].
    split; [|constructor].
    intros _ HS. split; [exact HS | constructor].
  - cbn [ds_loop].
    destruct (ds_step_nf g wbits hbits wrap slid Ins toks s Hg HI Havo) as [HT | [HC | HR]].
    + destruct HT as (slid1 & Ins1 & Estep & HI1 & Ets1 & Eout1 & Eavo1 & Hdnx1 & Hcons1 & Ebs1 & HTI1).
      rewrite Estep.
      exists (ds_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HI1|]. split; [constructor|]. split; [constructor|].
      split; [cbn [EvChain]; rewrite Ets1, Eout1, Eavo1; repeat split; reflexivity|].
      split; [exact Hdnx1|]. split; [exact Hcons1|]. split; [cbn [EvTile]; exact Ebs1|].
      split; [rewrite Eavo1; exact Havo|].
      split; [|constructor].
      intros _ HS. split; [exact (HTI1 HS) | constructor].
    + destruct HC as (s1 & evs1 & slid1 & Ins1 & toks1 & Estep & HI1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
                      & HTl1 & Havo1 & HTI1 & HSp1).
      rewrite Estep.
      destruct (IH g wbits hbits wrap slid1 Ins1 toks1 s1 Hg HI1 Havo1)
        as (s' & evs2 & slid' & Ins' & toks' & Erun & HI' & HFor2 & HLast2 & HCh2 & Hdnx2 & Hcons2 & HTl2
            & Havo' & HTI2 & HSp2).
      exists s', (evs1 ++ evs2), slid', Ins', toks'.
      split; [exact Erun|]. split; [exact HI'|].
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
      split; [|apply Forall_app; split; [exact HSp1 | exact HSp2]].
      intros Hlv HS.
      destruct (HTI1 Hlv HS) as (HS1 & HF1). destruct (HTI2 Hlv HS1) as (HS2 & HF2).
      split; [exact HS2 | apply Forall_app; split; assumption].
    + destruct HR as (s' & evs & slid' & Ins' & toks' & Estep & HI' & HFor & HLast & HCh & Hdnx & Hcons & HTl
                      & Eavo0 & HTI & HSpR).
      rewrite Estep.
      exists s', evs, slid', Ins', toks'.
      split; [reflexivity|]. split; [exact HI'|]. split; [exact HFor|]. split; [exact HLast|].
      split; [exact HCh|]. split; [exact Hdnx|]. split; [exact Hcons|]. split; [exact HTl|].
      split; [rewrite Eavo0; lia|]. split; [exact HTI | exact HSpR].
Qed.

(** [deflate_slow] at Z_NO_FLUSH: need_more, always. *)
Theorem deflate_slow_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    deflate_slow Z_NO_FLUSH s = (NeedMore, s')
    /\ DsInv g wrap slid' Ins' toks' s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> ZRSideInv g toks s -> ZRSideInv g toks' s' /\ Forall (EvSnapOk g) evs)
    (* D3 (a) (mmap-port) *)
    /\ Forall SpanOk evs.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Havo.
  destruct (ds_loop_nf (ds_fuel s) g wbits hbits wrap slid Ins toks s Hg HI Havo)
    as (s' & evs & slid' & Ins' & toks' & Erun & R).
  exists s', evs, slid', Ins', toks'. unfold deflate_slow. rewrite Erun. split; [reflexivity | exact R].
Qed.
