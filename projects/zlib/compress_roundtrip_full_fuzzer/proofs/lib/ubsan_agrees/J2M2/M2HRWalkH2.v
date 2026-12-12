(** * J2M2.M2HRWalkH2 — deflate_huff from a parked insert (       ,           ; M2 at the huff class)

    Part 2: the walk when inserts are parked.
    - [dh_body_view] / [dh_body_frame]: a huff trip reads no [insert] and changes neither the chains nor [insert];
    - [huff_body_p]: one trip at a parked state, through the view (            's DhStep at [ins_view]); the inserted
      set is re-chosen as what the chains reach (            's M2Reach), so it stays below the parked inserts;
    - [huff_first_fill]: at a parked state the lookahead is 0 ([HSt]'s last clause), so the call starts with a fill;
      it drains the parked inserts, or spends the input with lookahead at most 1 (            's M2Small);
    - [huff_short_loop]: when it does not drain them, the loop runs at most one trip, then answers need_more or
      breaks at lookahead 0 with the input spent.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwArmPre plain_halts.SwDrain plain_halts.SwStep plain_halts.SwLoop plain_halts.SwTail plain_halts.SwPend plain_halts.ZRTreeState
  plain_halts.DfArm plain_halts.DfIns plain_halts.DfArm1 plain_halts.DfArm2 plain_halts.DfStep plain_halts.DfLoop plain_halts.DfFast plain_halts.SwTailS plain_halts.DhPre plain_halts.DhStep plain_halts.DhLoop plain_halts.DhHuff plain_halts.SwLit plain_halts.SwEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1HuffCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M2.M2Pend ubsan_agrees.J2M2.M2Frame plain_halts.J2M2.M2Small plain_halts.J2M2.M2Fill plain_halts.J2M2.M2Tail plain_halts.J2M2.M2Reach ubsan_agrees.J2M2.M2Short plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRTail plain_halts.J2M2.M2HRRun plain_halts.J2M2.M2HRWalkH.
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

(** ** 1. One trip at the view *)

Lemma fb_view_h : forall last s,
  flush_block last (ins_view s) = (fst (flush_block last s), ins_view (snd (flush_block last s))).
Proof.
  intros last s. unfold flush_block. cbv zeta. rewrite fbo_view.
  cbn [ins_view d_strm setD_ls].
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); reflexivity.
Qed.

Lemma fb_snd_h : forall last s, snd (flush_block last s) = flush_block_only last s.
Proof. intros last s. unfold flush_block. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma dh_body_view : forall f p, step_erase (dh_body f (ins_view p)) (dh_body f p).
Proof.
  intros f p. unfold dh_body. cbv zeta. unfold ins_view. lsimp.
  match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
  - lazymatch goal with |- step_erase ?L ?R =>
      lazymatch L with context [flush_block 0 ?X0] =>
        lazymatch R with context [flush_block 0 ?Xk] =>
          replace (flush_block 0 X0) with (fst (flush_block 0 Xk), ins_view (snd (flush_block 0 Xk)))
            by (rewrite <- fb_view_h; reflexivity);
          destruct (flush_block 0 Xk) as [[bs|] s4]
        end end end;
      cbn [fst snd step_erase]; [split; reflexivity | reflexivity].
  - cbn [step_erase]. reflexivity.
Qed.

Lemma dh_body_frame : forall f p,
  (forall x, dh_body f p <> DsBreak x)
  /\ ls_head (d_ls (stp (dh_body f p))) = ls_head (d_ls p)
  /\ ls_prev (d_ls (stp (dh_body f p))) = ls_prev (d_ls p)
  /\ ls_insert (d_ls (stp (dh_body f p))) = ls_insert (d_ls p)
  /\ ls_strstart (d_ls (stp (dh_body f p))) = ls_strstart (d_ls p) + 1
  /\ ls_lookahead (d_ls (stp (dh_body f p))) = ls_lookahead (d_ls p) - 1
  /\ zs_in (d_strm (stp (dh_body f p))) = zs_in (d_strm p)
  /\ d_status (stp (dh_body f p)) = d_status p.
Proof.
  intros f p. unfold dh_body. cbv zeta. lsimp.
  match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
  - match goal with |- context [flush_block 0 ?X] =>
      pose proof (fb_snd_h 0 X) as Esn; pose proof (fbo_frame 0 X) as (Els & Ein & Est);
      destruct (flush_block 0 X) as [[bs|] s4] end;
      cbn [snd] in Esn; rewrite <- Esn in Els, Ein, Est; cbn [stp];
      (split; [intros x E; discriminate E|]); rewrite Els, Ein, Est; lsimp; repeat split; reflexivity.
  - cbn [stp]. lsimp. split; [intros x E; discriminate E|]. repeat split; reflexivity.
Qed.

(** One trip at a parked state with one byte of lookahead. *)
Lemma huff_body_p : forall g wbits hbits wrap slid Ins toks p f,
  GeomOk2 g wbits hbits -> DsInvHP g wrap slid Ins toks p -> BsFloor g p -> DfSide (d_ls p) ->
  0 <= zs_availout (d_strm p) -> ls_lookahead (d_ls p) = 1 ->
  Forall (WinOkTok (dg_max_dist g)) toks ->
  Forall LitTok toks ->
  exists x evs slid' toks',
    (dh_body f p = DsCont x \/ (dh_body f p = DsRet NeedMore x /\ zs_availout (d_strm x) = 0))
    /\ DsInvHP g wrap slid' (reach_of g (d_ls x)) toks' x /\ BsFloor g x /\ DfSide (d_ls x)
    /\ 0 <= zs_availout (d_strm x)
    /\ WRun g wrap slid p evs slid' x
    /\ ls_lookahead (d_ls x) = 0 /\ zs_in (d_strm x) = zs_in (d_strm p)
    /\ ls_insert (d_ls x) = ls_insert (d_ls p)
    /\ d_cfg x = d_cfg p /\ d_wrap x = d_wrap p /\ d_status x = d_status p
    /\ Forall (WinOkTok (dg_max_dist g)) toks'
    (* D3 (a) huff (g-residue): the queue stays literal *)
    /\ Forall LitTok toks'.
Proof.
  intros g wbits hbits wrap slid Ins toks p f Hg [HIv HPv] HBsf HSide Havo Hla1 Hwt Hlit.
  assert (Eneedv : dh_need (ins_view p) = false)
    by (unfold dh_need, ins_view; lsimp; rewrite Hla1; reflexivity).
  assert (Estep : dh_step Z_FINISH (ins_view p) = dh_body Z_FINISH (ins_view p)).
  { unfold dh_step. rewrite Eneedv. cbn [andb]. unfold dh_fill. rewrite Eneedv. reflexivity. }
  pose proof (dh_body_view f p) as Herase. rewrite (dh_body_flush f Z_FINISH) in Herase.
  pose proof (dh_body_frame f p) as (Hnb & Ehd & Epv & Eins & Ess & Ela & Ein & Est).
  pose proof (dh_step_finish g wbits hbits wrap slid Ins toks (ins_view p) Hg HIv HBsf HSide Havo) as Hfin.
  rewrite Estep in Hfin.
  pose proof (dsinvh_cfg _ _ _ _ _ _ HIv) as Ecfgv. pose proof (dsinvh_wrap _ _ _ _ _ _ HIv) as Ewrv.
  unfold ins_view in Ecfgv, Ewrv. lsimp.
  pose proof HIv as [h0 HI0].
  pose proof (di_chain _ _ _ _ _ _ HI0) as HCh0.
  destruct HPv as [[Hi0 Hi1] Hlt].
  revert Herase Hnb Ehd Epv Eins Ess Ela Ein Est.
  destruct (dh_body f p) as [x|bs x|x]; intros Herase Hnb Ehd Epv Eins Ess Ela Ein Est; cbn [stp] in *.
  - revert Herase Hfin. destruct (dh_body Z_FINISH (ins_view p)) as [a|b a|a]; intros Herase Hfin;
      cbn [step_erase] in Herase; try contradiction.
    subst a.
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [Hcont | (s' & _ & _ & _ & _ & Eret & _)]];
      [discriminate Ebrk | | discriminate Eret].
    destruct Hcont as (s' & evs & slid' & Ins' & toks' & Econt & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons'
                       & HT' & Havo' & _ & Hsn & _ & HB' & HWl & HLl).
    destruct (HWl Hwt) as (HWt' & HWe').
    destruct (HLl Hlit) as (HLt' & HLe').
    pose proof (lit_spanok_all _ _ _ _ _ _ Hg HO' HLe') as HSp'.
    injection Econt as <-.
    pose proof (dsinvh_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (dsinvh_wrap _ _ _ _ _ _ HI') as Ewr'.
    unfold ins_view in Ecfg', Ewr'. lsimp.
    destruct HI' as [h' HIh'].
    exists x, evs, slid', toks'.
    split; [left; reflexivity|].
    split.
    { split; [exists h'; exact (dsinv_reach _ _ _ _ _ _ HIh')|].
      unfold pend_ok. rewrite Eins, Ess. split; [lia|]. intros q R.
      assert (HIq : Ins q).
      { refine (reach_of_step g Ins _ (d_ls x) HCh0 _ _ _ q R); unfold ins_view; lsimp;
          [exact Epv | exact Ehd | lia]. }
      pose proof (Hlt q HIq). lia. }
    split; [exact HB'|]. split; [exact HD'|]. split; [exact Havo'|].
    split; [split; [exact HO'|]; split; [exact H0'|]; split; [exact HCh'|]; split; [exact Hdnx'|];
            split; [exact Hcons'|]; split; [exact HT'|]; split; [exact Hsn|]; split; [exact HWe' | exact HSp']|].
    split; [lia|]. split; [exact Ein|]. split; [exact Eins|].
    split; [congruence|]. split; [congruence|]. split; [exact Est|]. split; [exact HWt' | exact HLt'].
  - revert Herase Hfin. destruct (dh_body Z_FINISH (ins_view p)) as [a|b a|a]; intros Herase Hfin;
      cbn [step_erase] in Herase; try contradiction.
    destruct Herase as (<- & ->).
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [(s' & _ & _ & _ & _ & Econt & _) | Hret]];
      [discriminate Ebrk | discriminate Econt |].
    destruct Hret as (s' & evs & slid' & Ins' & toks' & Eret & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
                      & Hav0 & Hsn & _ & HB' & HWl & HLl).
    destruct (HWl Hwt) as (HWt' & HWe').
    destruct (HLl Hlit) as (HLt' & HLe').
    pose proof (lit_spanok_all _ _ _ _ _ _ Hg HO' HLe') as HSp'.
    injection Eret as -> <-.
    pose proof (dsinvh_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (dsinvh_wrap _ _ _ _ _ _ HI') as Ewr'.
    unfold ins_view in Ecfg', Ewr'. lsimp.
    destruct HI' as [h' HIh'].
    exists x, evs, slid', toks'.
    split; [right; split; [reflexivity | exact Hav0]|].
    split.
    { split; [exists h'; exact (dsinv_reach _ _ _ _ _ _ HIh')|].
      unfold pend_ok. rewrite Eins, Ess. split; [lia|]. intros q R.
      assert (HIq : Ins q).
      { refine (reach_of_step g Ins _ (d_ls x) HCh0 _ _ _ q R); unfold ins_view; lsimp;
          [exact Epv | exact Ehd | lia]. }
      pose proof (Hlt q HIq). lia. }
    split; [exact HB'|]. split; [exact HD'|]. split; [exact (Z.eq_le_incl _ _ (eq_sym Hav0))|].
    split; [split; [exact HO'|]; split; [exact H0'|]; split; [exact HCh'|]; split; [exact Hdnx'|];
            split; [exact Hcons'|]; split; [exact HT'|]; split; [exact Hsn|]; split; [exact HWe' | exact HSp']|].
    split; [lia|]. split; [exact Ein|]. split; [exact Eins|].
    split; [congruence|]. split; [congruence|]. split; [exact Est|]. split; [exact HWt' | exact HLt'].
  - exfalso. exact (Hnb x eq_refl).
Qed.

(** ** 2. The first fill from a parked insert *)

Lemma dh_loop_S : forall n f s, dh_loop (S n) f s
  = match dh_step f s with DsCont s' => dh_loop n f s' | DsRet bs s' => (Some bs, s') | DsBreak s' => (None, s') end.
Proof. reflexivity. Qed.

Lemma side_steppres : forall g slid slid' s sf,
  StepPres g slid slid' (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) ->
  BsFloor g sf /\ DfSide (d_ls sf) /\ 0 <= zs_availout (d_strm sf).
Proof.
  intros g slid slid' s sf HSP HB HS Ha.
  split; [exact (bsfloor_steppres _ _ _ _ _ _ _ HSP HB)|].
  split; [unfold DfSide in *; rewrite (sp_ma _ _ _ _ _ _ _ HSP), (sp_pl _ _ _ _ _ _ _ HSP),
           (sp_ml _ _ _ _ _ _ _ HSP); exact HS|].
  rewrite (sp_avout _ _ _ _ _ _ _ HSP). exact Ha.
Qed.

Lemma huff_first_fill : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> HSt g wrap slid Ins toks s -> ls_insert (d_ls s) <> 0 ->
  exists slid1 Ins1,
    dh_need s = true
    /\ DsInvHP g wrap slid1 Ins1 toks (dh_fill s)
    /\ ins_ok (dh_fill s) /\ BsFloor g (dh_fill s) /\ DfSide (d_ls (dh_fill s))
    /\ 0 <= zs_availout (d_strm (dh_fill s))
    /\ StepPres g slid slid1 (d_ls s) (d_ls (dh_fill s)) (d_strm s) (d_strm (dh_fill s))
    /\ d_ts (dh_fill s) = d_ts s /\ d_status (dh_fill s) = d_status s
    /\ d_cfg (dh_fill s) = d_cfg s /\ d_wrap (dh_fill s) = d_wrap s
    /\ dh_fill (dh_fill s) = dh_fill s /\ ds_fuel (dh_fill s) = ds_fuel s
    /\ d_cfg s = g /\ d_wrap s = wrap
    /\ (ls_insert (d_ls (dh_fill s)) = 0
        \/ (zs_in (d_strm (dh_fill s)) = []
            /\ (ls_lookahead (d_ls (dh_fill s)) + ls_insert (d_ls (dh_fill s)) < MIN_MATCH
                \/ ls_lookahead (d_ls (dh_fill s)) = 0))).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg (HP & Hsm & HBsf & HSide & Havo & Hla0 & _) Hins.
  pose proof (Hla0 Hins) as Hla.
  assert (En : dh_need s = true) by (unfold dh_need; rewrite Hla; reflexivity).
  assert (Eds : ds_need s = true) by exact (dh_need_ds s En).
  assert (Efill : dh_fill s = ds_fill s) by (unfold dh_fill, ds_fill; rewrite En, Eds; reflexivity).
  pose proof HP as [HIv HPv].
  pose proof (dsinvh_cfg _ _ _ _ _ _ HIv) as Ecfg. pose proof (dsinvh_wrap _ _ _ _ _ _ HIv) as Ewr.
  pose proof (dsinvh_win _ _ _ _ _ _ HIv) as HWv.
  unfold ins_view in Ecfg, Ewr, HWv. cbn [d_cfg d_wrap d_ls d_strm setD_ls] in Ecfg, Ewr, HWv.
  pose proof (wininv_unins g slid (d_ls s) (d_strm s) 0 HWv) as HW.
  assert (HK : CkInv (d_wrap s) (d_strm s)).
  { destruct HIv as [h HIh]. pose proof (di_ck _ _ _ _ _ _ HIh) as HK.
    unfold ins_view in HK. cbn [d_strm setD_ls] in HK. rewrite Ewr. exact HK. }
  pose proof (g2_geom _ _ _ Hg) as HG.
  destruct (fill_pend_h (dh_need s) g wbits hbits wrap slid Ins toks s Hg HP)
    as (slid1 & Ins1 & HP1 & HSP & Ets & Est & Ecfg1 & Ewr1).
  fold (dh_fill s) in HP1, HSP, Ets, Est, Ecfg1, Ewr1.
  assert (Hi0 : 0 <= ls_insert (d_ls s)) by (destruct HPv as ((Hi & _) & _); exact Hi).
  assert (Hmd : 0 <= dg_max_dist (d_cfg s))
    by (rewrite Ecfg; pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  destruct (fill_ok (dh_need s) s Hi0 Hmd Hsm) as (Hsm1 & Hi1). fold (dh_fill s) in Hsm1, Hi1.
  destruct (side_steppres g slid slid1 s (dh_fill s) HSP HBsf HSide Havo) as (HBsf1 & HSide1 & Havo1).
  exists slid1, Ins1.
  split; [exact En|]. split; [exact HP1|]. split; [exact Hsm1|].
  split; [exact HBsf1|]. split; [exact HSide1|]. split; [exact Havo1|].
  split; [exact HSP|]. split; [exact Ets|]. split; [exact Est|]. split; [exact Ecfg1|]. split; [exact Ewr1|].
  split; [exact (dh_fill_idem g slid s HG Ecfg HW HK)|].
  split; [exact (fuel_fill g slid slid1 s (dh_fill s) HW HSP)|].
  split; [exact Ecfg|]. split; [exact Ewr|].
  destruct (Z.eq_dec (ls_insert (d_ls (dh_fill s))) 0) as [E0|E0]; [left; exact E0|right].
  rewrite Efill in E0 |- *.
  exact (fill_short_ok g slid s HG Ecfg HW HK Hi0 ltac:(rewrite <- Ecfg; exact Hmd) Hsm E0).
Qed.

(** D3 (a) huff (g-residue, mmap-port       ): a fill from a parked state leaves room for the lookahead *)
Lemma hp_fill_entry : forall g wbits hbits wrap slid Ins toks s, GeomOk2 g wbits hbits ->
  DsInvHP g wrap slid Ins toks s ->
  ls_strstart (d_ls (fill_if true s)) + MIN_LOOKAHEAD <= 2 * dg_w_size g.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg [HIv _].
  pose proof (dsinvh_cfg _ _ _ _ _ _ HIv) as Ecfg. pose proof (dsinvh_win _ _ _ _ _ _ HIv) as HWv.
  unfold ins_view in Ecfg, HWv. cbn [d_cfg d_ls d_strm setD_ls] in Ecfg, HWv.
  pose proof (wininv_unins g slid (d_ls s) (d_strm s) 0 HWv) as HW.
  pose proof (wi_room _ _ _ _ HW) as Hr. pose proof (wi_wsize _ _ _ _ HW) as Hw. pose proof (wi_la _ _ _ _ HW) as Hl.
  rewrite <- Ecfg. apply SwEntry.fill_true_entry; [rewrite Ecfg; exact (g2_geom _ _ _ Hg) | rewrite Ecfg; lia].
Qed.

(** ** 3. The loop when the first fill leaves inserts parked *)

Lemma huff_short_loop : forall g wbits hbits wrap slid Ins toks s f,
  GeomOk2 g wbits hbits -> HSt g wrap slid Ins toks s -> ls_insert (d_ls s) <> 0 ->
  ls_insert (d_ls (dh_fill s)) <> 0 ->
  exists ob s' evs slid' Ins' toks',
    dh_loop (ds_fuel s) f s = (ob, s')
    /\ HSt g wrap slid' Ins' toks' s'
    /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
    /\ ((ob = None /\ f <> Z_NO_FLUSH /\ ls_strstart (d_ls s') + MIN_LOOKAHEAD <= 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ (f = Z_NO_FLUSH \/ zs_availout (d_strm s') = 0))).
Proof.
  intros g wbits hbits wrap slid Ins toks s f Hg HS Hins Hins1.
  pose proof HS as (HP0 & _).
  pose proof (hst_win _ _ _ _ _ _ HS) as Hwt.
  pose proof (hst_lit _ _ _ _ _ _ HS) as HLt0.
  destruct (huff_first_fill g wbits hbits wrap slid Ins toks s Hg HS Hins)
    as (slid1 & Ins1 & En & HP1 & Hsm1 & HBsf1 & HSide1 & Havo1 & HSP & Ets & Est & Ecfg1 & Ewr1 & Hid & Efu
        & Ecfg & Ewr & [E0 | (Hin1 & Hsmall)]); [contradiction|].
  pose proof HP1 as [_ ((Hi1 & _) & _)].
  assert (Hfuel : exists n, ds_fuel s = S (S n)) by (exists (pred (pred (ds_fuel s))); unfold ds_fuel; lia).
  destruct Hfuel as [n Efuel]. rewrite Efuel, dh_loop_S.
  pose proof (g2_geom _ _ _ Hg) as HG.
  assert (Hmd : 0 <= dg_max_dist g) by (pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  unfold MIN_MATCH in Hsmall.
  destruct (Z.eq_dec (ls_lookahead (d_ls (dh_fill s))) 0) as [L0|L0].
  - (* the fill came back empty *)
    assert (Enf : dh_need (dh_fill s) = true) by (unfold dh_need; rewrite L0; reflexivity).
    assert (Estep : dh_step f s
                    = if Z.eqb f Z_NO_FLUSH then DsRet NeedMore (dh_fill s) else DsBreak (dh_fill s))
      by (unfold dh_step; rewrite En, Enf; reflexivity).
    rewrite Estep.
    assert (HSf : HSt g wrap slid1 Ins1 toks (dh_fill s))
      by (split; [exact HP1|]; split; [exact Hsm1|]; split; [exact HBsf1|]; split; [exact HSide1|];
          split; [exact Havo1|]; split; [intros _; exact L0|]; split; [exact Hwt | exact HLt0]).
    destruct (Z.eqb_spec f Z_NO_FLUSH) as [Ef|Ef].
    + exists (Some NeedMore), (dh_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HSf|]. split; [exact (wrun_fill g wrap slid slid1 s _ HSP Ets)|].
      split; [exact Ecfg1|]. split; [exact Ewr1|]. split; [exact Est|]. split; [exact L0|]. split; [exact Hin1|].
      right. split; [reflexivity | left; exact Ef].
    + exists None, (dh_fill s), [], slid1, Ins1, toks.
      split; [reflexivity|]. split; [exact HSf|]. split; [exact (wrun_fill g wrap slid slid1 s _ HSP Ets)|].
      split; [exact Ecfg1|]. split; [exact Ewr1|]. split; [exact Est|]. split; [exact L0|]. split; [exact Hin1|].
      left. split; [reflexivity|]. split; [exact Ef|].
      unfold dh_fill. rewrite En. exact (hp_fill_entry g wbits hbits wrap slid Ins toks s Hg HP0).
  - (* one byte of lookahead: one trip, then a fill that finds nothing *)
    pose proof (wi_la _ _ _ _ (sp_inv _ _ _ _ _ _ _ HSP)) as Hlann.
    assert (L1 : ls_lookahead (d_ls (dh_fill s)) = 1) by lia.
    assert (Enf : dh_need (dh_fill s) = false) by (unfold dh_need; rewrite L1; reflexivity).
    assert (Estep : dh_step f s = dh_body f (dh_fill s)) by (unfold dh_step; rewrite En, Enf; reflexivity).
    rewrite Estep.
    destruct (huff_body_p g wbits hbits wrap slid1 Ins1 toks (dh_fill s) f Hg HP1 HBsf1 HSide1 Havo1 L1 Hwt HLt0)
      as (x & evs & slid' & toks' & Hstep & HPx & HBx & HSx & Havx & HRx & Lx & Inx & Insx & Ecx & Ewx & Estx
          & HWx & HLx).
    assert (Hsmx : ins_ok x) by (unfold ins_ok, ins_ok_l; right; exact Lx).
    pose proof (wrun_pre g wrap slid slid1 s (dh_fill s) evs slid' x HSP Ets HRx) as HRsx.
    destruct Hstep as [Ecnt | (Eret & Hav0)].
    + rewrite Ecnt.
      (* the second trip: lookahead 0, no input: the fill finds nothing *)
      assert (Hinx : zs_in (d_strm x) = []) by (rewrite Inx; exact Hin1).
      assert (Hix : 0 <= ls_insert (d_ls x)) by (rewrite Insx; exact Hi1).
      assert (Hmdx : 0 <= dg_max_dist (d_cfg x)) by (rewrite Ecx, Ecfg1, Ecfg; exact Hmd).
      assert (Enx : dh_need x = true) by (unfold dh_need; rewrite Lx; reflexivity).
      destruct (fill_nil true x Hinx Hix Hmdx) as (Lxf & Inxf).
      assert (Efx : dh_fill x = fill_if true x) by (unfold dh_fill; rewrite Enx; reflexivity).
      assert (Enxf : dh_need (dh_fill x) = true) by (unfold dh_need; rewrite Efx, Lxf, Lx; reflexivity).
      assert (Estepx : dh_step f x
                       = if Z.eqb f Z_NO_FLUSH then DsRet NeedMore (dh_fill x) else DsBreak (dh_fill x))
        by (unfold dh_step; rewrite Enx, Enxf; reflexivity).
      rewrite dh_loop_S, Estepx.
      destruct (fill_pend_h true g wbits hbits wrap slid' (reach_of g (d_ls x)) toks' x Hg HPx)
        as (slid2 & Ins2 & HP2 & HSP2 & Ets2 & Est2 & Ecfg2 & Ewr2).
      rewrite <- Efx in HP2, HSP2, Ets2, Est2, Ecfg2, Ewr2.
      destruct (fill_ok true x Hix Hmdx Hsmx) as (Hsm2 & _). rewrite <- Efx in Hsm2.
      destruct (side_steppres g slid' slid2 x (dh_fill x) HSP2 HBx HSx Havx) as (HB2 & HS2 & Hav2).
      assert (Lxf' : ls_lookahead (d_ls (dh_fill x)) = 0) by (rewrite Efx, Lxf; exact Lx).
      assert (Inxf' : zs_in (d_strm (dh_fill x)) = []) by (rewrite Efx; exact Inxf).
      assert (HSx2 : HSt g wrap slid2 Ins2 toks' (dh_fill x))
        by (split; [exact HP2|]; split; [exact Hsm2|]; split; [exact HB2|]; split; [exact HS2|];
            split; [exact Hav2|]; split; [intros _; exact Lxf'|]; split; [exact HWx | exact HLx]).
      assert (Edn : zs_done (d_strm (dh_fill x)) = zs_done (d_strm x)).
      { pose proof (sp_cons _ _ _ _ _ _ _ HSP2) as Hc. rewrite Inxf', Hinx, !app_nil_r in Hc. exact Hc. }
      pose proof (wrun_app g wrap slid slid' slid2 s x (dh_fill x) evs []
                    HRsx (wrun_fill g wrap slid' slid2 x _ HSP2 Ets2) Edn) as HR2.
      destruct (Z.eqb_spec f Z_NO_FLUSH) as [Ef|Ef].
      * exists (Some NeedMore), (dh_fill x), (evs ++ []), slid2, Ins2, toks'.
        split; [reflexivity|]. split; [exact HSx2|]. split; [exact HR2|].
        split; [congruence|]. split; [congruence|]. split; [congruence|].
        split; [exact Lxf'|]. split; [exact Inxf'|]. right. split; [reflexivity | left; exact Ef].
      * exists None, (dh_fill x), (evs ++ []), slid2, Ins2, toks'.
        split; [reflexivity|]. split; [exact HSx2|]. split; [exact HR2|].
        split; [congruence|]. split; [congruence|]. split; [congruence|].
        split; [exact Lxf'|]. split; [exact Inxf'|]. left. split; [reflexivity|]. split; [exact Ef|].
        rewrite Efx. exact (hp_fill_entry g wbits hbits wrap slid' _ toks' x Hg HPx).
    + rewrite Eret.
      exists (Some NeedMore), x, evs, slid', (reach_of g (d_ls x)), toks'.
      split; [reflexivity|].
      split; [split; [exact HPx|]; split; [exact Hsmx|]; split; [exact HBx|]; split; [exact HSx|];
              split; [exact Havx|]; split; [intros _; exact Lx|]; split; [exact HWx | exact HLx]|].
      split; [exact HRsx|].
      split; [congruence|]. split; [congruence|]. split; [congruence|].
      split; [exact Lx|]. split; [rewrite Inx; exact Hin1|]. right. split; [reflexivity | right; exact Hav0].
Qed.
