(** * J2M2.M2HRWalkR — deflate_rle's loop from M2's open state at the rle class, any insert parked (       ,
                )

    The rle twin of M2HRWalkH / M2HRWalkH2 / M2HRCallH.  deflate_rle fills whenever [lookahead <= MAX_MATCH], so at a
    parked state (lookahead at most 1, by [ins_ok]) every call starts with a fill, and the class state needs no
    extra clause ([RSt]).  When that fill leaves inserts parked, the input is spent: at Z_NO_FLUSH the loop answers
    need_more at once; at any other flush it runs at most one trip (a literal: a run needs MIN_MATCH bytes of
    lookahead), then breaks.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.SwEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwArmPre plain_halts.SwDrain plain_halts.SwStep plain_halts.SwLoop plain_halts.SwTail plain_halts.SwPend plain_halts.ZRTreeState
  plain_halts.DfArm plain_halts.DfIns plain_halts.DfArm1 plain_halts.DfArm2 plain_halts.DfStep plain_halts.DfLoop plain_halts.DfFast plain_halts.SwTailS plain_halts.DrFill plain_halts.DrPre plain_halts.DrArm1 plain_halts.DrStep plain_halts.DrLoop plain_halts.DrRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1RleCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M2.M2Pend ubsan_agrees.J2M2.M2Frame plain_halts.J2M2.M2Small plain_halts.J2M2.M2Fill plain_halts.J2M2.M2Tail plain_halts.J2M2.M2Reach ubsan_agrees.J2M2.M2Short plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRTail plain_halts.J2M2.M2HRRun.
(* the class-free pieces of the huff files: [ds_tail_ins0], [fuel_fill], [side_steppres], [fb_view_h], [fb_snd_h],
   [fuel_bound] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkH2 ubsan_agrees.J2M2.M2HRCallH.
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

(** ** 1. Steps, loops and fills *)

Lemma dr_step_flush : forall f s, f <> Z_NO_FLUSH -> dr_step f s = dr_step Z_FINISH s.
Proof.
  intros f s Hf. unfold dr_step.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity.
  rewrite (dr_body_flush f Z_FINISH). reflexivity.
Qed.

Lemma dr_loop_flush : forall n f s, f <> Z_NO_FLUSH -> dr_loop n f s = dr_loop n Z_FINISH s.
Proof.
  induction n as [|n IH]; intros f s Hf; [reflexivity|].
  cbn [dr_loop]. rewrite (dr_step_flush f s Hf).
  destruct (dr_step Z_FINISH s) as [d|b d|d]; [rewrite (IH f d Hf)|..]; reflexivity.
Qed.

Lemma dr_loop_S : forall n f s, dr_loop (S n) f s
  = match dr_step f s with DsCont s' => dr_loop n f s' | DsRet bs s' => (Some bs, s') | DsBreak s' => (None, s') end.
Proof. reflexivity. Qed.

Lemma dr_need_ds : forall s, dr_need s = true -> ds_need s = true.
Proof.
  intros s E. unfold dr_need, ds_need in *. apply Z.leb_le in E. apply Z.ltb_lt.
  unfold MAX_MATCH, MIN_LOOKAHEAD in *. lia.
Qed.

Lemma dr_fill_idem : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  dr_fill (dr_fill s) = dr_fill s.
Proof.
  intros g slid s Hg Ecfg HW HK.
  destruct (dr_need s) eqn:En.
  - pose proof (dr_need_ds s En) as Eds.
    pose proof (ds_fill_idem g slid s Hg Ecfg HW HK) as Hid. unfold ds_fill in Hid. rewrite Eds in Hid.
    unfold dr_fill. rewrite En.
    destruct (dr_need (fill_if true s)) eqn:En2; [|reflexivity].
    rewrite (dr_need_ds _ En2) in Hid. exact Hid.
  - unfold dr_fill. rewrite En. cbn [fill_if]. rewrite En. reflexivity.
Qed.

Lemma dr_step_fill : forall f s, dr_fill (dr_fill s) = dr_fill s -> dr_step f s = dr_step f (dr_fill s).
Proof.
  intros f s Hid. unfold dr_step at 2. rewrite Hid.
  unfold dr_step.
  destruct (dr_need s) eqn:En.
  - cbn [andb]. destruct (dr_need (dr_fill s)) eqn:Enf; [reflexivity|].
    replace (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0) with false; [reflexivity|].
    unfold dr_need in Enf. apply Z.leb_gt in Enf. symmetry. apply Z.eqb_neq. unfold MAX_MATCH in Enf. lia.
  - assert (Ef : dr_fill s = s) by (unfold dr_fill; rewrite En; reflexivity).
    rewrite Ef, En. reflexivity.
Qed.

Lemma dr_loop_fill : forall n f s, dr_fill (dr_fill s) = dr_fill s ->
  dr_loop (S n) f s = dr_loop (S n) f (dr_fill s).
Proof. intros n f s Hid. cbn [dr_loop]. rewrite (dr_step_fill f s Hid). reflexivity. Qed.

(** ** 2. The class state *)

(** r2:             's [ins_ok] (few parked inserts, or lookahead 0, as after a level-0 switch). *)
Definition RSt (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (s : DSt) : Prop :=
  DsInvRP g wrap slid Ins toks s /\ ins_ok s /\ BsFloor g s /\ DfSide (d_ls s) /\ 0 <= zs_availout (d_strm s)
  (* D1b (mmap-port): D2's window clause on the pending tokens *)
  /\ Forall (WinOkTok (dg_max_dist g)) toks.

Lemma rst_win : forall g wrap slid Ins toks s, RSt g wrap slid Ins toks s -> Forall (WinOkTok (dg_max_dist g)) toks.
Proof. intros g wrap slid Ins toks s (_ & _ & _ & _ & _ & Hw). exact Hw. Qed.

Lemma rst_of_dsinvr : forall g wrap slid Ins toks s, DsInvR g wrap slid Ins toks s -> BsFloor g s ->
  DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) toks -> RSt g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s HI HB HS Ha Hw.
  pose proof HI as [h [m Hh]]. pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ Hh)) as E0.
  cbn [d_ls setD_ls] in E0. unfold rset in E0. lsimp.
  split; [exact (dsinvrp_of_dsinvr _ _ _ _ _ _ HI)|].
  split; [exact (ins_ok_ins0 s E0)|].
  split; [exact HB|]. split; [exact HS|]. split; [exact Ha | exact Hw].
Qed.


(** ** 4. One trip at a parked state *)

(** With less than MIN_MATCH bytes of lookahead an rle trip is a huff trip: a literal. *)
Lemma dr_body_dh : forall f p, ls_lookahead (d_ls p) < MIN_MATCH -> dr_body f p = dh_body f p.
Proof.
  intros f p Hla. unfold dr_body, dh_body. cbv zeta.
  cbn [ls_lookahead ls_matchlen setL_matchlen ls_window ls_strstart].
  replace (Z.leb MIN_MATCH (ls_lookahead (d_ls p))) with false by (symmetry; apply Z.leb_gt; exact Hla).
  cbn [andb].
  replace (Z.leb MIN_MATCH 0) with false by reflexivity.
  reflexivity.
Qed.

Lemma rle_body_p : forall g wbits hbits wrap slid Ins toks p f,
  GeomOk2 g wbits hbits -> 0 < dg_level g -> DsInvRP g wrap slid Ins toks p -> BsFloor g p -> DfSide (d_ls p) ->
  0 <= zs_availout (d_strm p) -> ls_lookahead (d_ls p) = 1 ->
  fill_if true (ins_view p) = ins_view p ->
  Forall (WinOkTok (dg_max_dist g)) toks ->
  exists x evs slid' toks',
    (dr_body f p = DsCont x \/ (dr_body f p = DsRet NeedMore x /\ zs_availout (d_strm x) = 0))
    /\ DsInvRP g wrap slid' (reach_of g (d_ls x)) toks' x /\ BsFloor g x /\ DfSide (d_ls x)
    /\ 0 <= zs_availout (d_strm x)
    /\ WRun g wrap slid p evs slid' x
    /\ ls_lookahead (d_ls x) = 0 /\ zs_in (d_strm x) = zs_in (d_strm p)
    /\ ls_insert (d_ls x) = ls_insert (d_ls p)
    /\ d_cfg x = d_cfg p /\ d_wrap x = d_wrap p /\ d_status x = d_status p
    /\ Forall (WinOkTok (dg_max_dist g)) toks'.
Proof.
  intros g wbits hbits wrap slid Ins toks p f Hg Hlv [HIv HPv] HBsf HSide Havo Hla1 Hnoop Hwt.
  assert (Hla3 : ls_lookahead (d_ls p) < MIN_MATCH) by (rewrite Hla1; unfold MIN_MATCH; lia).
  assert (Hla3v : ls_lookahead (d_ls (ins_view p)) < MIN_MATCH) by (unfold ins_view; lsimp; exact Hla3).
  assert (Eneedv : dr_need (ins_view p) = true) by (unfold dr_need, ins_view; lsimp; rewrite Hla1; reflexivity).
  assert (Efv : dr_fill (ins_view p) = ins_view p) by (unfold dr_fill; rewrite Eneedv; exact Hnoop).
  assert (Estep : dr_step Z_FINISH (ins_view p) = dr_body Z_FINISH (ins_view p)).
  { unfold dr_step. rewrite Efv, Eneedv.
    replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity.
    replace (Z.eqb (ls_lookahead (d_ls (ins_view p))) 0) with false
      by (symmetry; apply Z.eqb_neq; unfold ins_view; lsimp; rewrite Hla1; discriminate).
    reflexivity. }
  pose proof (dh_body_view f p) as Herase.
  rewrite <- (dr_body_dh f p Hla3), <- (dr_body_dh f (ins_view p) Hla3v) in Herase.
  rewrite (dr_body_flush f Z_FINISH) in Herase.
  pose proof (dh_body_frame f p) as (Hnb & Ehd & Epv & Eins & Ess & Ela & Ein & Est).
  rewrite <- (dr_body_dh f p Hla3) in Hnb, Ehd, Epv, Eins, Ess, Ela, Ein, Est.
  pose proof (dr_step_finish g wbits hbits wrap slid Ins toks (ins_view p) Hg HIv HBsf HSide Havo) as Hfin.
  rewrite Estep in Hfin.
  pose proof (dsinvr_cfg _ _ _ _ _ _ HIv) as Ecfgv. pose proof (dsinvr_wrap _ _ _ _ _ _ HIv) as Ewrv.
  unfold ins_view in Ecfgv, Ewrv. lsimp.
  pose proof HIv as [h0 [m0 HI0]].
  pose proof (di_chain _ _ _ _ _ _ HI0) as HCh0.
  destruct HPv as [[Hi0 Hi1] Hlt].
  revert Herase Hnb Ehd Epv Eins Ess Ela Ein Est.
  destruct (dr_body f p) as [x|bs x|x]; intros Herase Hnb Ehd Epv Eins Ess Ela Ein Est; cbn [stp] in *.
  - revert Herase Hfin. destruct (dr_body Z_FINISH (ins_view p)) as [a|b a|a]; intros Herase Hfin;
      cbn [step_erase] in Herase; try contradiction.
    subst a.
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [Hcont | (s' & _ & _ & _ & _ & Eret & _)]];
      [discriminate Ebrk | | discriminate Eret].
    destruct Hcont as (s' & evs & slid' & Ins' & toks' & Econt & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons'
                       & HT' & Havo' & _ & Hsn & HEvX & HB' & HWl).
    destruct (HWl Hwt) as (HWt' & HWe').
    injection Econt as <-.
    pose proof (dsinvr_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (dsinvr_wrap _ _ _ _ _ _ HI') as Ewr'.
    unfold ins_view in Ecfg', Ewr'. lsimp.
    destruct HI' as [h' [m' HIh']].
    exists x, evs, slid', toks'.
    split; [left; reflexivity|].
    split.
    { split; [exists h', m'; exact (dsinv_reach _ _ _ _ _ _ HIh')|].
      unfold pend_ok. rewrite Eins, Ess. split; [lia|]. intros q R.
      assert (HIq : Ins q).
      { refine (reach_of_step g Ins _ (d_ls x) HCh0 _ _ _ q R); unfold ins_view, rset; lsimp;
          [exact Epv | exact Ehd | lia]. }
      pose proof (Hlt q HIq). lia. }
    split; [exact HB'|]. split; [exact HD'|]. split; [exact Havo'|].
    split; [split; [exact HO'|]; split; [exact H0'|]; split; [exact HCh'|]; split; [exact Hdnx'|];
            split; [exact Hcons'|]; split; [exact HT'|]; split; [exact Hsn|]; split; [exact HWe' | apply (spanok_all _ _ _ _ Hg); eapply Forall_impl; [|exact (HEvX Hlv)]; intros e He; exact (proj2 (proj2 He))]|].
    split; [lia|]. split; [exact Ein|]. split; [exact Eins|].
    split; [congruence|]. split; [congruence|]. split; [exact Est | exact HWt'].
  - revert Herase Hfin. destruct (dr_body Z_FINISH (ins_view p)) as [a|b a|a]; intros Herase Hfin;
      cbn [step_erase] in Herase; try contradiction.
    destruct Herase as (<- & ->).
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [(s' & _ & _ & _ & _ & Econt & _) | Hret]];
      [discriminate Ebrk | discriminate Econt |].
    destruct Hret as (s' & evs & slid' & Ins' & toks' & Eret & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
                      & Hav0 & Hsn & HEvX & HB' & HWl).
    destruct (HWl Hwt) as (HWt' & HWe').
    injection Eret as -> <-.
    pose proof (dsinvr_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (dsinvr_wrap _ _ _ _ _ _ HI') as Ewr'.
    unfold ins_view in Ecfg', Ewr'. lsimp.
    destruct HI' as [h' [m' HIh']].
    exists x, evs, slid', toks'.
    split; [right; split; [reflexivity | exact Hav0]|].
    split.
    { split; [exists h', m'; exact (dsinv_reach _ _ _ _ _ _ HIh')|].
      unfold pend_ok. rewrite Eins, Ess. split; [lia|]. intros q R.
      assert (HIq : Ins q).
      { refine (reach_of_step g Ins _ (d_ls x) HCh0 _ _ _ q R); unfold ins_view, rset; lsimp;
          [exact Epv | exact Ehd | lia]. }
      pose proof (Hlt q HIq). lia. }
    split; [exact HB'|]. split; [exact HD'|]. split; [exact (Z.eq_le_incl _ _ (eq_sym Hav0))|].
    split; [split; [exact HO'|]; split; [exact H0'|]; split; [exact HCh'|]; split; [exact Hdnx'|];
            split; [exact Hcons'|]; split; [exact HT'|]; split; [exact Hsn|]; split; [exact HWe' | apply (spanok_all _ _ _ _ Hg); eapply Forall_impl; [|exact (HEvX Hlv)]; intros e He; exact (proj2 (proj2 He))]|].
    split; [lia|]. split; [exact Ein|]. split; [exact Eins|].
    split; [congruence|]. split; [congruence|]. split; [exact Est | exact HWt'].
  - exfalso. exact (Hnb x eq_refl).
Qed.

(** ** 5. The first fill from a parked insert *)

Lemma rle_first_fill : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> RSt g wrap slid Ins toks s -> ls_insert (d_ls s) <> 0 ->
  exists slid1 Ins1,
    dr_need s = true
    /\ DsInvRP g wrap slid1 Ins1 toks (dr_fill s)
    /\ ins_ok (dr_fill s) /\ BsFloor g (dr_fill s) /\ DfSide (d_ls (dr_fill s))
    /\ 0 <= zs_availout (d_strm (dr_fill s))
    /\ StepPres g slid slid1 (d_ls s) (d_ls (dr_fill s)) (d_strm s) (d_strm (dr_fill s))
    /\ d_ts (dr_fill s) = d_ts s /\ d_status (dr_fill s) = d_status s
    /\ d_cfg (dr_fill s) = d_cfg s /\ d_wrap (dr_fill s) = d_wrap s
    /\ dr_fill (dr_fill s) = dr_fill s /\ ds_fuel (dr_fill s) = ds_fuel s
    /\ d_cfg s = g /\ d_wrap s = wrap
    /\ (ls_lookahead (d_ls (dr_fill s)) < MIN_LOOKAHEAD ->
        forall b, fill_if b (ins_view (dr_fill s)) = ins_view (dr_fill s))
    /\ (ls_insert (d_ls (dr_fill s)) = 0
        \/ (zs_in (d_strm (dr_fill s)) = []
            /\ (ls_lookahead (d_ls (dr_fill s)) + ls_insert (d_ls (dr_fill s)) < MIN_MATCH
                \/ ls_lookahead (d_ls (dr_fill s)) = 0))).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (HP & Hsm & HBsf & HSide & Havo & _) Hins.
  pose proof HP as [HIv HPv].
  assert (Hi0 : 0 <= ls_insert (d_ls s)) by (destruct HPv as ((Hi & _) & _); exact Hi).
  assert (Hla1 : ls_lookahead (d_ls s) <= 1).
  { destruct Hsm as [Hs | Hs]; [pose proof (Hs Hins) as Hs'; unfold MIN_MATCH in Hs'; lia | lia]. }
  assert (En : dr_need s = true) by (unfold dr_need; apply Z.leb_le; unfold MAX_MATCH; lia).
  assert (Eds : ds_need s = true) by exact (dr_need_ds s En).
  assert (Efill : dr_fill s = ds_fill s) by (unfold dr_fill, ds_fill; rewrite En, Eds; reflexivity).
  pose proof (dsinvr_cfg _ _ _ _ _ _ HIv) as Ecfg. pose proof (dsinvr_wrap _ _ _ _ _ _ HIv) as Ewr.
  pose proof (dsinvr_win _ _ _ _ _ _ HIv) as HWv.
  unfold ins_view in Ecfg, Ewr, HWv. cbn [d_cfg d_wrap d_ls d_strm setD_ls] in Ecfg, Ewr, HWv.
  pose proof (wininv_unins g slid (d_ls s) (d_strm s) 0 HWv) as HW.
  assert (HK : CkInv (d_wrap s) (d_strm s)).
  { destruct HIv as [h [m HIh]]. pose proof (di_ck _ _ _ _ _ _ HIh) as HK.
    unfold ins_view in HK. cbn [d_strm setD_ls] in HK. rewrite Ewr. exact HK. }
  pose proof (g2_geom _ _ _ Hg) as HG.
  destruct (fill_pend_r (dr_need s) g wbits hbits wrap slid Ins toks s Hg HP)
    as (slid1 & Ins1 & HP1 & HSP & Ets & Est & Ecfg1 & Ewr1).
  fold (dr_fill s) in HP1, HSP, Ets, Est, Ecfg1, Ewr1.
  assert (Hmd : 0 <= dg_max_dist (d_cfg s))
    by (rewrite Ecfg; pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  destruct (fill_ok (dr_need s) s Hi0 Hmd Hsm) as (Hsm1 & Hi1). fold (dr_fill s) in Hsm1, Hi1.
  destruct (side_steppres g slid slid1 s (dr_fill s) HSP HBsf HSide Havo) as (HBsf1 & HSide1 & Havo1).
  exists slid1, Ins1.
  split; [exact En|]. split; [exact HP1|]. split; [exact Hsm1|].
  split; [exact HBsf1|]. split; [exact HSide1|]. split; [exact Havo1|].
  split; [exact HSP|]. split; [exact Ets|]. split; [exact Est|]. split; [exact Ecfg1|]. split; [exact Ewr1|].
  split; [exact (dr_fill_idem g slid s HG Ecfg HW HK)|].
  split; [exact (fuel_fill g slid slid1 s (dr_fill s) HW HSP)|].
  split; [exact Ecfg|]. split; [exact Ewr|].
  split; [rewrite Efill; intros Hshort b; exact (fill_view_noop g slid s HG Ecfg HW HK Eds Hshort b)|].
  destruct (Z.eq_dec (ls_insert (d_ls (dr_fill s))) 0) as [E0|E0]; [left; exact E0|right].
  rewrite Efill in E0 |- *.
  exact (fill_short_ok g slid s HG Ecfg HW HK Hi0 ltac:(rewrite <- Ecfg; exact Hmd) Hsm E0).
Qed.

(** ** 6. The loop when the first fill leaves inserts parked *)

Lemma rle_short_loop : forall g wbits hbits wrap slid Ins toks s f,
  GeomOk2 g wbits hbits -> 0 < dg_level g -> RSt g wrap slid Ins toks s -> ls_insert (d_ls s) <> 0 ->
  ls_insert (d_ls (dr_fill s)) <> 0 ->
  exists ob s' evs slid' Ins' toks',
    dr_loop (ds_fuel s) f s = (ob, s')
    /\ RSt g wrap slid' Ins' toks' s'
    /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ zs_in (d_strm s') = []
    /\ ((ob = None /\ f <> Z_NO_FLUSH /\ ls_lookahead (d_ls s') = 0
         (* D3 (a) (mmap-port): the break is right after a fill *)
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ (f = Z_NO_FLUSH \/ zs_availout (d_strm s') = 0))).
Proof.
  intros g wbits hbits wrap slid Ins toks s f Hg Hlv HS Hins Hins1.
  (* D3 (a) (mmap-port): the window at the class state, for the fills' slide test *)
  pose proof HS as ((HIvs & _) & _).
  pose proof (dsinvr_win _ _ _ _ _ _ HIvs) as HWvs.
  unfold ins_view in HWvs. cbn [d_ls d_strm setD_ls] in HWvs.
  pose proof (wininv_unins g slid (d_ls s) (d_strm s) 0 HWvs) as HWs.
  pose proof (rst_win _ _ _ _ _ _ HS) as Hwt.
  destruct (rle_first_fill g wbits hbits wrap slid Ins toks s Hg HS Hins)
    as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
        & Ecfg & Ewr & Hnoop & [E0 | (Hin1 & Hsmall)]); [contradiction|].
  pose proof HP1 as [_ ((Hi1 & _) & _)].
  pose proof (wi_la _ _ _ _ (sp_inv _ _ _ _ _ _ _ HSP)) as Hlann.
  assert (Hfuel : exists n, ds_fuel s = S (S n)) by (exists (pred (pred (ds_fuel s))); unfold ds_fuel; lia).
  destruct Hfuel as [n Efuel]. rewrite Efuel, dr_loop_S.
  pose proof (g2_geom _ _ _ Hg) as HG.
  assert (Hmd : 0 <= dg_max_dist g) by (pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  unfold MIN_MATCH in Hsmall.
  assert (Enf : dr_need (dr_fill s) = true) by (unfold dr_need; apply Z.leb_le; unfold MAX_MATCH; lia).
  assert (HSf : RSt g wrap slid1 Ins1 toks (dr_fill s))
    by (split; [exact HP1|]; split; [exact Hsm1|]; split; [exact HBsf1|]; split; [exact HSide1|]; split; [exact Havo1 | exact Hwt]).
  destruct (Z.eqb_spec f Z_NO_FLUSH) as [Ef|Ef].
  - (* Z_NO_FLUSH: need_more at the fill *)
    assert (Estep : dr_step f s = DsRet NeedMore (dr_fill s))
      by (unfold dr_step; rewrite En, Enf, Ef; reflexivity).
    rewrite Estep.
    exists (Some NeedMore), (dr_fill s), [], slid1, Ins1, toks.
    split; [reflexivity|]. split; [exact HSf|]. split; [exact (wrun_fill g wrap slid slid1 s _ HSP Ets)|].
    split; [exact Ecfg1|]. split; [exact Ewr1|]. split; [exact Est|]. split; [exact Hin1|].
    right. split; [reflexivity | left; exact Ef].
  - destruct (Z.eq_dec (ls_lookahead (d_ls (dr_fill s))) 0) as [L0|L0].
    + assert (Estep : dr_step f s = DsBreak (dr_fill s)).
      { unfold dr_step. rewrite En, Enf, L0.
        replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Ef). reflexivity. }
      rewrite Estep.
      exists None, (dr_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HSf|]. split; [exact (wrun_fill g wrap slid slid1 s _ HSP Ets)|].
      split; [exact Ecfg1|]. split; [exact Ewr1|]. split; [exact Est|]. split; [exact Hin1|].
      left. split; [reflexivity|]. split; [exact Ef|]. split; [exact L0|].
      assert (Hents : ls_strstart (d_ls (dr_fill s)) + MIN_LOOKAHEAD <= 2 * dg_w_size g).
      { unfold dr_fill. rewrite En. rewrite <- Ecfg. apply SwEntry.fill_true_entry; rewrite Ecfg; [exact HG|].
        pose proof (wi_room _ _ _ _ HWs). pose proof (wi_wsize _ _ _ _ HWs). pose proof (wi_la _ _ _ _ HWs).
        lia. }
      unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hents; lia.
    + assert (L1 : ls_lookahead (d_ls (dr_fill s)) = 1) by lia.
      assert (Estep : dr_step f s = dr_body f (dr_fill s)).
      { unfold dr_step. rewrite En, Enf.
        replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Ef).
        replace (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0) with false by (symmetry; apply Z.eqb_neq; exact L0).
        reflexivity. }
      rewrite Estep.
      assert (Hnv : fill_if true (ins_view (dr_fill s)) = ins_view (dr_fill s))
        by (apply Hnoop; rewrite L1; unfold MIN_LOOKAHEAD; lia).
      destruct (rle_body_p g wbits hbits wrap slid1 Ins1 toks (dr_fill s) f Hg Hlv HP1 HBsf1 HSide1 Havo1 L1 Hnv Hwt)
        as (x & evs & slid' & toks' & Hstep & HPx & HBx & HSx & Havx & HRx & Lx & Inx & Insx & Ecx & Ewx & Estx
            & HWx).
      assert (Hsmx : ins_ok x) by (unfold ins_ok, ins_ok_l; right; exact Lx).
      pose proof (wrun_pre g wrap slid slid1 s (dr_fill s) evs slid' x HSP Ets HRx) as HRsx.
      destruct Hstep as [Ecnt | (Eret & Hav0)].
      * rewrite Ecnt.
        assert (Hinx : zs_in (d_strm x) = []) by (rewrite Inx; exact Hin1).
        assert (Hix : 0 <= ls_insert (d_ls x)) by (rewrite Insx; exact Hi1).
        assert (Hmdx : 0 <= dg_max_dist (d_cfg x)) by (rewrite Ecx, Ecfg1, Ecfg; exact Hmd).
        assert (Enx : dr_need x = true) by (unfold dr_need; rewrite Lx; reflexivity).
        destruct (fill_nil true x Hinx Hix Hmdx) as (Lxf & Inxf).
        assert (Efx : dr_fill x = fill_if true x) by (unfold dr_fill; rewrite Enx; reflexivity).
        assert (Lxf' : ls_lookahead (d_ls (dr_fill x)) = 0) by (rewrite Efx, Lxf; exact Lx).
        assert (Estepx : dr_step f x = DsBreak (dr_fill x)).
        { unfold dr_step. rewrite Enx, Lxf'.
          replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Ef).
          rewrite andb_false_r. reflexivity. }
        rewrite dr_loop_S, Estepx.
        destruct (fill_pend_r true g wbits hbits wrap slid' (reach_of g (d_ls x)) toks' x Hg HPx)
          as (slid2 & Ins2 & HP2 & HSP2 & Ets2 & Est2 & Ecfg2 & Ewr2).
        rewrite <- Efx in HP2, HSP2, Ets2, Est2, Ecfg2, Ewr2.
        destruct (fill_ok true x Hix Hmdx Hsmx) as (Hsm2 & _). rewrite <- Efx in Hsm2.
        destruct (side_steppres g slid' slid2 x (dr_fill x) HSP2 HBx HSx Havx) as (HB2 & HS2 & Hav2).
        assert (Inxf' : zs_in (d_strm (dr_fill x)) = []) by (rewrite Efx; exact Inxf).
        assert (Edn : zs_done (d_strm (dr_fill x)) = zs_done (d_strm x)).
        { pose proof (sp_cons _ _ _ _ _ _ _ HSP2) as Hc. rewrite Inxf', Hinx, !app_nil_r in Hc. exact Hc. }
        pose proof (wrun_app g wrap slid slid' slid2 s x (dr_fill x) evs []
                      HRsx (wrun_fill g wrap slid' slid2 x _ HSP2 Ets2) Edn) as HR2.
        exists None, (dr_fill x), (evs ++ []), slid2, Ins2, toks'.
        split; [reflexivity|].
        split; [split; [exact HP2|]; split; [exact Hsm2|]; split; [exact HB2|]; split; [exact HS2|]; split; [exact Hav2 | exact HWx]|].
        split; [exact HR2|].
        split; [congruence|]. split; [congruence|]. split; [congruence|].
        split; [exact Inxf'|]. left. split; [reflexivity|]. split; [exact Ef|]. split; [exact Lxf'|].
        assert (Ecxg : d_cfg x = g) by congruence.
        pose proof HPx as (HIvx & _).
        pose proof (dsinvr_win _ _ _ _ _ _ HIvx) as HWvx.
        unfold ins_view in HWvx. cbn [d_ls d_strm setD_ls] in HWvx.
        pose proof (wininv_unins g slid' (d_ls x) (d_strm x) 0 HWvx) as HWx'.
        assert (Hents : ls_strstart (d_ls (dr_fill x)) + MIN_LOOKAHEAD <= 2 * dg_w_size g).
        { rewrite Efx. rewrite <- Ecxg. apply SwEntry.fill_true_entry; rewrite Ecxg; [exact HG|].
          pose proof (wi_room _ _ _ _ HWx'). pose proof (wi_wsize _ _ _ _ HWx'). pose proof (wi_la _ _ _ _ HWx').
          lia. }
        unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hents; lia.
      * rewrite Eret.
        exists (Some NeedMore), x, evs, slid', (reach_of g (d_ls x)), toks'.
        split; [reflexivity|].
        split; [split; [exact HPx|]; split; [exact Hsmx|]; split; [exact HBx|]; split; [exact HSx|]; split; [exact Havx | exact HWx]|].
        split; [exact HRsx|].
        split; [congruence|]. split; [congruence|]. split; [congruence|].
        split; [rewrite Inx; exact Hin1|]. right. split; [reflexivity | right; exact Hav0].
Qed.

(** ** 7. The loop from the class state *)

Theorem rle_loop_p : forall g wbits hbits wrap slid Ins toks s f,
  GeomOk2 g wbits hbits -> 0 < dg_level g -> RSt g wrap slid Ins toks s -> f <> Z_NO_FLUSH ->
  exists ob s' evs slid' Ins' toks',
    dr_loop (ds_fuel s) f s = (ob, s')
    /\ RSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0)).
Proof.
  intros g wbits hbits wrap slid Ins toks s f Hg Hlv HS Hf.
  pose proof (rst_win _ _ _ _ _ _ HS) as Hwt.
  assert (Hun : forall slid0 Ins0 s0 n, DsInvR g wrap slid0 Ins0 toks s0 -> BsFloor g s0 -> DfSide (d_ls s0) ->
            0 <= zs_availout (d_strm s0) ->
            zlen (zs_in (d_strm s0)) + ls_lookahead (d_ls s0) < Z.of_nat n ->
            exists ob s' evs slid' Ins' toks',
              dr_loop n f s0 = (ob, s')
              /\ RSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid0 s0 evs slid' s'
              /\ d_cfg s' = d_cfg s0 /\ d_wrap s' = d_wrap s0 /\ d_status s' = d_status s0
              /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
                  \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0))).
  { intros slid0 Ins0 s0 n HI0 HB0 HS0 Ha0 Hn.
    rewrite (dr_loop_flush n f s0 Hf).
    destruct (dr_loop_finish n g wbits hbits wrap slid0 Ins0 toks s0 Hg HI0 HB0 HS0 Ha0 Hn)
      as (s1 & evs1 & slid1 & Ins1 & toks1 & ob & Erun & HI1 & HSide1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
          & HTl1 & Hout & HSnapl & HEvX1 & HBsf1 & HWl).
    destruct (HWl Hwt) as (HWt1 & HWe1).
    pose proof (dr_loop_status _ _ _ _ _ Erun) as Est1.
    pose proof (dsinvr_cfg _ _ _ _ _ _ HI1) as Ec1. pose proof (dsinvr_cfg _ _ _ _ _ _ HI0) as Ec0.
    pose proof (dsinvr_wrap _ _ _ _ _ _ HI1) as Ew1. pose proof (dsinvr_wrap _ _ _ _ _ _ HI0) as Ew0.
    exists ob, s1, evs1, slid1, Ins1, toks1.
    split; [exact Erun|].
    split.
    { apply (rst_of_dsinvr _ _ _ _ _ _ HI1 HBsf1 HSide1); [|exact HWt1].
      destruct Hout as [(_ & _ & _ & Ha & _) | (_ & Ha)]; [exact Ha | rewrite Ha; lia]. }
    split.
    { split; [exact HFor1|]. split; [exact HLast1|]. split; [exact HCh1|]. split; [exact Hdnx1|].
      split; [exact Hcons1|]. split; [exact HTl1|]. split; [exact HSnapl|].
      split; [exact HWe1 | apply (spanok_all _ _ _ _ Hg); eapply Forall_impl; [|exact (HEvX1 Hlv)];
                           intros e He; exact (proj2 (proj2 He))]. }
    split; [congruence|]. split; [congruence|]. split; [exact Est1|].
    destruct Hout as [(Eob & Hla & Hin & _ & Hent) | (Eob & Ha)]; [left | right]; unfold MAX_MATCH in *;
      repeat split; first [assumption | lia]. }
  pose proof HS as (HP & Hsm & HBsf & HSide & Havo & _).
  destruct (Z.eq_dec (ls_insert (d_ls s)) 0) as [I0|I0].
  - apply (Hun slid Ins s (ds_fuel s) (dsinvr_of_rp _ _ _ _ _ _ I0 HP) HBsf HSide Havo).
    apply fuel_bound. exact (wi_la _ _ _ _ (dsinvr_win _ _ _ _ _ _ (dsinvr_of_rp _ _ _ _ _ _ I0 HP))).
  - destruct (Z.eq_dec (ls_insert (d_ls (dr_fill s))) 0) as [J0|J0].
    + destruct (rle_first_fill g wbits hbits wrap slid Ins toks s Hg HS I0)
        as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
            & Ecfg & Ewr & _ & _).
      assert (HI1 : DsInvR g wrap slid1 Ins1 toks (dr_fill s)) by exact (dsinvr_of_rp _ _ _ _ _ _ J0 HP1).
      assert (Ef : exists n, ds_fuel s = S n) by (exists (pred (ds_fuel s)); unfold ds_fuel; lia).
      destruct Ef as [n En'].
      rewrite En', (dr_loop_fill n f s Hid), <- En'.
      destruct (Hun slid1 Ins1 (dr_fill s) (ds_fuel s) HI1 HBsf1 HSide1 Havo1
                  ltac:(rewrite <- Efu; apply fuel_bound;
                        exact (wi_la _ _ _ _ (dsinvr_win _ _ _ _ _ _ HI1))))
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hout).
      exists ob, s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|].
      split; [exact (wrun_pre g wrap slid slid1 s (dr_fill s) evs slid' s' HSP Ets HR)|].
      split; [congruence|]. split; [congruence|]. split; [congruence | exact Hout].
    + destruct (rle_short_loop g wbits hbits wrap slid Ins toks s f Hg Hlv HS I0 J0)
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hin' & Hout).
      exists ob, s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|]. split; [exact HR|].
      split; [exact Ec'|]. split; [exact Ew'|]. split; [exact Est'|].
      destruct Hout as [(Eob & _ & Hla' & Hss') | (Eob & [Ef | Ha])]; [left | contradiction | right].
      * split; [exact Eob|]. split; [exact Hla'|]. split; [exact Hin' | exact Hss'].
      * split; [exact Eob | exact Ha].
Qed.

Theorem rle_loop_nf_p : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> 0 < dg_level g -> RSt g wrap slid Ins toks s ->
  exists s' evs slid' Ins' toks',
    dr_loop (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')
    /\ RSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg Hlv HS.
  pose proof (rst_win _ _ _ _ _ _ HS) as Hwt.
  assert (Hun : forall slid0 Ins0 s0 n, DsInvR g wrap slid0 Ins0 toks s0 -> BsFloor g s0 -> DfSide (d_ls s0) ->
            0 <= zs_availout (d_strm s0) ->
            exists s' evs slid' Ins' toks',
              dr_loop n Z_NO_FLUSH s0 = (Some NeedMore, s')
              /\ RSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid0 s0 evs slid' s'
              /\ d_cfg s' = d_cfg s0 /\ d_wrap s' = d_wrap s0 /\ d_status s' = d_status s0).
  { intros slid0 Ins0 s0 n HI0 HB0 HS0 Ha0.
    destruct (dr_loop_nf n g wbits hbits wrap slid0 Ins0 toks s0 Hg HI0 HB0 HS0 Ha0)
      as (s1 & evs1 & slid1 & Ins1 & toks1 & Erun & HI1 & HSide1 & HBsf1 & HFor1 & HLast1 & HCh1 & Hdnx1 & Hcons1
          & HTl1 & Havo1 & HSnapl & HWl & HSpN1).
    destruct (HWl Hwt) as (HWt1 & HWe1).
    pose proof (dr_loop_status _ _ _ _ _ Erun) as Est1.
    pose proof (dsinvr_cfg _ _ _ _ _ _ HI1) as Ec1. pose proof (dsinvr_cfg _ _ _ _ _ _ HI0) as Ec0.
    pose proof (dsinvr_wrap _ _ _ _ _ _ HI1) as Ew1. pose proof (dsinvr_wrap _ _ _ _ _ _ HI0) as Ew0.
    exists s1, evs1, slid1, Ins1, toks1.
    split; [exact Erun|].
    split; [exact (rst_of_dsinvr _ _ _ _ _ _ HI1 HBsf1 HSide1 Havo1 HWt1)|].
    split.
    { split; [exact HFor1|]. split; [exact HLast1|]. split; [exact HCh1|]. split; [exact Hdnx1|].
      split; [exact Hcons1|]. split; [exact HTl1|]. split; [exact HSnapl|].
      split; [exact HWe1 | exact (HSpN1 Hlv)]. }
    split; [congruence|]. split; [congruence | exact Est1]. }
  pose proof HS as (HP & Hsm & HBsf & HSide & Havo & _).
  destruct (Z.eq_dec (ls_insert (d_ls s)) 0) as [I0|I0].
  - exact (Hun slid Ins s (ds_fuel s) (dsinvr_of_rp _ _ _ _ _ _ I0 HP) HBsf HSide Havo).
  - destruct (Z.eq_dec (ls_insert (d_ls (dr_fill s))) 0) as [J0|J0].
    + destruct (rle_first_fill g wbits hbits wrap slid Ins toks s Hg HS I0)
        as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
            & Ecfg & Ewr & _ & _).
      assert (HI1 : DsInvR g wrap slid1 Ins1 toks (dr_fill s)) by exact (dsinvr_of_rp _ _ _ _ _ _ J0 HP1).
      assert (Ef : exists n, ds_fuel s = S n) by (exists (pred (ds_fuel s)); unfold ds_fuel; lia).
      destruct Ef as [n En'].
      rewrite En', (dr_loop_fill n Z_NO_FLUSH s Hid).
      destruct (Hun slid1 Ins1 (dr_fill s) (S n) HI1 HBsf1 HSide1 Havo1)
        as (s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est').
      exists s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|].
      split; [exact (wrun_pre g wrap slid slid1 s (dr_fill s) evs slid' s' HSP Ets HR)|].
      split; [congruence|]. split; [congruence | congruence].
    + destruct (rle_short_loop g wbits hbits wrap slid Ins toks s Z_NO_FLUSH Hg Hlv HS I0 J0)
        as (ob & s' & evs & slid' & Ins' & toks' & E & HS' & HR & Ec' & Ew' & Est' & Hin' & Hout).
      destruct Hout as [(_ & Ef & _) | (Eob & _)]; [exfalso; exact (Ef eq_refl)|]. subst ob.
      exists s', evs, slid', Ins', toks'.
      split; [exact E|]. split; [exact HS'|]. split; [exact HR|].
      split; [exact Ec'|]. split; [exact Ew' | exact Est'].
Qed.
