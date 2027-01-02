(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DrStep — the deflate_rle walk, one [dr_step] trip at [Z_FINISH] (J2-S3).

    OWNER:              (J2-S3 RT half,           ).

    Mirror of DfStep.df_step_finish.  deflate_rle's two body arms are the landed arms themselves, applied at the
    witness state [sa] of DrPre.DsInvR (the post-fill state with [ins_h := h], [match_start := m],
    [match_length := 0], where DsInv holds):
      - the run arm (a match of distance 1): DrArm1.drb_arm1_inv (DfArm1's arm, skip-with-reseed advance), with
        [l1 := match_length := ML, match_start := strstart - 1, ins_h := h3 window strstart]; its match-quality
        premise is DrPre.rle_run_spec plus deflate_rle's three explicit byte tests;
      - the literal arm: DfArm2.dfb_arm2_inv, as in DhStep.
    Their results are read back on the real states, which differ from the arms' only in [ins_h] and [match_start]
    (DrFill.flush_block_only_ims).

    TRUST BOUNDARY: pure Gallina. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.SwEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.ZRTreeState Core.DfArm
  Core.DfArm2 Core.DrArm1 Core.DhPre Core.DrFill Core.DrPre.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp_all :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       ls_window ls_prev ls_head ls_insh ls_lookahead ls_strstart ls_matchavail ls_matchlen ls_prevlen
       ls_blockstart ls_matchstart ls_prevmatch ls_insert ls_highwater ls_windowsize
       setL_lookahead setL_strstart setL_matchavail setL_matchlen setL_insh
       setL_prevlen setL_matchstart setL_blockstart rset
       fst snd] in *.

(** Read an arm's state back on the real one: they differ only in [ins_h] and [match_start]. *)
Ltac rset_back A S :=
  let E := fresh "Eback" in
  assert (E : A = setD_ls (rset (ls_insh (d_ls A)) (ls_matchstart (d_ls A)) (d_ls S)) S) by reflexivity;
  rewrite E in *; clear E.

Lemma if_if_and : forall (A : Type) (b1 b2 : bool) (x y : A),
  (if b1 then (if b2 then x else y) else y) = (if b1 && b2 then x else y).
Proof. intros A [|] [|] x y; reflexivity. Qed.

(** D3 (a) (mmap-port): rle refills at lookahead <= MAX_MATCH, so after a trip's fill
    [strstart + MAX_MATCH < window_size]: either the fill ran (SwEntry.fill_true_entry: strstart + MIN_LOOKAHEAD
    <= window_size), or the lookahead exceeds MAX_MATCH and WinInv's room bounds strstart. *)
Lemma dr_fill_entry : forall g wrap slid Ins toks s h m, GeomOk g ->
  DsInv g wrap slid Ins toks (setD_ls (rset h m (d_ls s)) s) ->
  ls_strstart (d_ls (dr_fill s)) + MAX_MATCH < 2 * dg_w_size g.
Proof.
  intros g wrap slid Ins toks s h m Hg HI.
  pose proof (di_win _ _ _ _ _ _ HI) as HW. pose proof (di_cfg _ _ _ _ _ _ HI) as Ec.
  pose proof (wi_room _ _ _ _ HW) as Hr. pose proof (wi_wsize _ _ _ _ HW) as Hws.
  pose proof (wi_la _ _ _ _ HW) as Hla.
  clear HW HI. dsimp_all.
  unfold dr_fill, dr_need.
  destruct (Z.leb_spec (ls_lookahead (d_ls s)) MAX_MATCH) as [Hle|Hgt].
  - subst g.
    pose proof (SwEntry.fill_true_entry s Hg ltac:(lia)) as H.
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. lia.
  - cbn [fill_if]. lia.
Qed.

(** An event whose         's strstart is inside the window, and whose start is too, spans less than it. *)
Lemma ev_span_lt : forall g wrap done ev,
  EvOk g wrap done ev -> ls_strstart (d_ls (fe_s ev)) < 2 * dg_w_size g ->
  0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g.
Proof.
  intros g wrap done ev HE Hss Hb.
  destruct HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsp & _). lia.
Qed.

Theorem dr_step_finish : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvR g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  (* BREAK: input drained *)
  (exists s' slid' Ins',
      dr_step Z_FINISH s = DsBreak s'
      /\ DsInvR g wrap slid' Ins' toks s'
      /\ DfSide (d_ls s')
      /\ ls_lookahead (d_ls s') = 0
      /\ zs_in (d_strm s') = []
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s')
         = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ slid' + ls_blockstart (d_ls s') = slid + ls_blockstart (d_ls s)
      /\ d_ts s' = d_ts s
      /\ zs_out (d_strm s') = zs_out (d_strm s)
      /\ zs_availout (d_strm s') = zs_availout (d_strm s)
      /\ BsFloor g s'
      (* D3 (a) (mmap-port): the break state is a fill's result *)
      /\ ls_strstart (d_ls s') + MAX_MATCH < 2 * dg_w_size g)
  \/ (* CONT *)
  (exists s' evs slid' Ins' toks',
      dr_step Z_FINISH s = DsCont s'
      /\ DsInvR g wrap slid' Ins' toks' s'
      /\ DfSide (d_ls s')
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s))
                     (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s'))
                     (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s')
         = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s))
                    (slid' + ls_blockstart (d_ls s'))
      /\ 0 <= zs_availout (d_strm s')
      /\ zlen (zs_in (d_strm s')) + ls_lookahead (d_ls s')
         < zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)
      /\ (0 < dg_level g -> DfSnap (d_ts s) ->
          DfSnap (d_ts s')
          /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
      /\ (0 < dg_level g -> Forall (fun ev =>
           (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g)
           /\ (ls_blockstart (d_ls (fe_s ev)) < 0 ->
               dg_max_dist g < fe_end ev - fe_start ev)
           (* D3 (a) (mmap-port): a block whose start is in the window spans less than the window *)
           /\ (0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g)) evs)
      /\ BsFloor g s'
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs))
  \/ (* RET: avail_out exhausted at a flush *)
  (exists s' evs slid' Ins' toks',
      dr_step Z_FINISH s = DsRet NeedMore s'
      /\ DsInvR g wrap slid' Ins' toks' s'
      /\ DfSide (d_ls s')
      /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
      /\ Forall (fun ev => fe_last ev = 0) evs
      /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s))
                     (zs_availout (d_strm s))
                     (ts_bw (d_ts s')) (zs_out (d_strm s'))
                     (zs_availout (d_strm s'))
      /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
      /\ zs_done (d_strm s') ++ zs_in (d_strm s')
         = zs_done (d_strm s) ++ zs_in (d_strm s)
      /\ EvTile evs (slid + ls_blockstart (d_ls s))
                    (slid' + ls_blockstart (d_ls s'))
      /\ zs_availout (d_strm s') = 0
      /\ (0 < dg_level g -> DfSnap (d_ts s) ->
          DfSnap (d_ts s')
          /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
      /\ (0 < dg_level g -> Forall (fun ev =>
           (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g)
           /\ (ls_blockstart (d_ls (fe_s ev)) < 0 ->
               dg_max_dist g < fe_end ev - fe_start ev)
           (* D3 (a) (mmap-port): a block whose start is in the window spans less than the window *)
           /\ (0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g)) evs)
      /\ BsFloor g s'
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HIr HBsf HSide Havo.
  assert (Hmd : 1 <= dg_max_dist g) by (destruct (g2_geom _ _ _ Hg) as [Elo _ Emd]; lia).
  destruct HIr as (h & m & HI0).
  (* ---- the fill, at the witness ---- *)
  destruct (dsinvr_fill_if (dr_need s) g wbits hbits wrap slid Ins toks s h m Hg ltac:(lia) HI0)
    as (slid1 & Ins1 & h1 & m1 & HIa & HP1 & Ets1 & Ecfg1 & Ewrap1).
  change (fill_if (dr_need s) s) with (dr_fill s) in *.
  set (sf := dr_fill s) in *.
  pose proof (dr_fill_entry g wrap slid Ins toks s h m (g2_geom _ _ _ Hg) HI0) as Hent.
  fold sf in Hent.
  pose proof (sp_out _ _ _ _ _ _ _ HP1) as Eout1.
  pose proof (sp_avout _ _ _ _ _ _ _ HP1) as Eavo1.
  pose proof (sp_cons _ _ _ _ _ _ _ HP1) as Econs1.
  destruct (sp_donex _ _ _ _ _ _ _ HP1) as (nd1 & Ednx1).
  pose proof (sp_ss _ _ _ _ _ _ _ HP1) as Ess1.
  pose proof (sp_bs _ _ _ _ _ _ _ HP1) as Ebs1.
  pose proof (sp_ma _ _ _ _ _ _ _ HP1) as Ema1.
  pose proof (sp_pl _ _ _ _ _ _ _ HP1) as Epl1.
  pose proof (sp_ml _ _ _ _ _ _ _ HP1) as Emlf1.
  pose proof (sp_lagrow _ _ _ _ _ _ _ HP1) as Elag1.
  pose proof (bsfloor_steppres _ _ _ _ _ _ _ HP1 HBsf) as HBsf1.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI0)) as Hla0.
  pose proof (wi_done _ _ _ _ (di_win _ _ _ _ _ _ HI0)) as Hd0.
  pose proof (di_win _ _ _ _ _ _ HIa) as HWa. unfold rset in HWa.
  pose proof (wi_done _ _ _ _ HWa) as Hd1.
  pose proof (wi_la _ _ _ _ HWa) as Hla1'.
  pose proof (di_cfg _ _ _ _ _ _ HIa) as Ecfgf.
  dsimp_all.
  assert (Havof : 0 <= zs_availout (d_strm sf)) by lia.
  assert (HBsf1' : BsFloor g sf) by exact HBsf1.
  assert (HSidef : DfSide (d_ls sf)).
  { destruct HSide as (Hma0 & Hpl2 & Hml02).
    refine (conj _ (conj _ _)).
    - congruence.
    - rewrite Epl1. exact Hpl2.
    - rewrite Emlf1. exact Hml02. }
  assert (Hm1 : zlen (zs_in (d_strm sf)) + ls_lookahead (d_ls sf)
              = zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)).
  { assert (Ezl : zlen (zs_done (d_strm sf)) + zlen (zs_in (d_strm sf))
                = zlen (zs_done (d_strm s)) + zlen (zs_in (d_strm s)))
      by (unfold zlen; rewrite <- !Nat2Z.inj_add, <- !length_app, Econs1;
          reflexivity).
    lia. }
  (* ---- the top of the trip ---- *)
  destruct (dr_need s && (Z.eqb (ls_lookahead (d_ls sf)) 0)) eqn:Ebrk.
  - (* BREAK *)
    left.
    pose proof Ebrk as Ebrk'.
    apply andb_true_iff in Ebrk'. destruct Ebrk' as [Eneed Ela0].
    apply Z.eqb_eq in Ela0.
    exists sf, slid1, Ins1.
    split.
    { unfold dr_step. fold sf.
      replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity.
      rewrite andb_false_r. rewrite Ebrk. reflexivity. }
    pose proof (dr_fill_drain g wbits hbits wrap slid Ins toks s h m Hg ltac:(lia) HI0 Eneed Ela0) as Hdrain.
    repeat apply conj; try assumption.
    all: first [ (exists h1, m1; exact HIa) | (exists nd1; exact Ednx1) | (rewrite Ets1; reflexivity)
               | exact Hdrain | exact HSidef
               | exact (proj1 HSidef) | exact (proj1 (proj2 HSidef)) | exact (proj2 (proj2 HSidef))
               | exact HBsf1' | lia ].
  - (* the body runs *)
    assert (Estep : dr_step Z_FINISH s = dr_body Z_FINISH sf).
    { unfold dr_step. fold sf.
      replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity.
      rewrite andb_false_r. rewrite Ebrk. reflexivity. }
    assert (Hla1 : 1 <= ls_lookahead (d_ls sf)).
    { apply andb_false_iff in Ebrk.
      destruct Ebrk as [Eneed|Ela0].
      - unfold dr_need in Eneed. apply Z.leb_gt in Eneed. unfold MAX_MATCH in Eneed. lia.
      - apply Z.eqb_neq in Ela0. lia. }
    (* the arms' common state: the witness with match_length := 0 *)
    set (sa := setD_ls (setL_matchlen 0 (rset h1 m1 (d_ls sf))) sf).
    assert (HIs : DsInv g wrap slid1 Ins1 toks sa) by exact (dsinv_ml0 _ _ _ _ _ _ HIa).
    pose proof (di_chain _ _ _ _ _ _ HIs) as HCs.
    assert (Etsa : d_ts sa = d_ts s) by (unfold sa; dsimp_all; exact Ets1).
    assert (Estra : d_strm sa = d_strm sf) by reflexivity.
    assert (Ebsa : ls_blockstart (d_ls sa) = ls_blockstart (d_ls sf)) by reflexivity.
    assert (Essa : ls_strstart (d_ls sa) = ls_strstart (d_ls sf)) by reflexivity.
    assert (Elaa : ls_lookahead (d_ls sa) = ls_lookahead (d_ls sf)) by reflexivity.
    assert (Ezina : zlen (zs_in (d_strm sa)) = zlen (zs_in (d_strm sf))) by reflexivity.
    assert (Eavoa : zs_availout (d_strm sa) = zs_availout (d_strm sf)) by reflexivity.
    destruct HSidef as (Hmaf & Hplf & Hmlf).
    set (hh := h3 g (ls_window (d_ls sf)) (ls_strstart (d_ls sf))).
    unfold dr_body in Estep. cbv zeta in Estep. rewrite Ecfgf in Estep.
    set (l0 := setL_matchlen 0 (d_ls sf)) in Estep.
    set (pv := ls_window l0 (ls_strstart l0 - 1)) in Estep.
    (* which arm: a run needs three bytes of lookahead, a byte before strstart, and three bytes equal to it *)
    rewrite if_if_and in Estep.
    destruct ((Z.leb MIN_MATCH (ls_lookahead l0)) && (Z.ltb 0 (ls_strstart l0))
              && ((Z.eqb (ls_window l0 (ls_strstart l0)) pv)
                  && (Z.eqb (ls_window l0 (ls_strstart l0 + 1)) pv)
                  && (Z.eqb (ls_window l0 (ls_strstart l0 + 2)) pv))) eqn:Ec.
    + (* ======== RUN arm ======== *)
      apply andb_true_iff in Ec. destruct Ec as [Ec1 Ec2].
      apply andb_true_iff in Ec1. destruct Ec1 as [Ec1a Ec1b].
      apply Z.leb_le in Ec1a. apply Z.ltb_lt in Ec1b.
      apply andb_true_iff in Ec2. destruct Ec2 as [Ec2 Ec2c]. apply andb_true_iff in Ec2.
      destruct Ec2 as [Ec2a Ec2b].
      apply Z.eqb_eq in Ec2a, Ec2b, Ec2c.
      set (rr := rle_run (Z.to_nat MAX_MATCH) (ls_window l0) (ls_strstart l0) pv 3) in Estep.
      destruct (rle_run_spec (Z.to_nat MAX_MATCH) (ls_window l0) (ls_strstart l0) pv 3
                  ltac:(unfold MAX_MATCH; lia)) as (Hrr & Hrun).
      fold rr in Hrr, Hrun.
      set (ML := if Z.ltb (ls_lookahead l0) rr then ls_lookahead l0 else rr) in Estep.
      assert (HML : MIN_MATCH <= ML <= ls_lookahead l0 /\ ML <= MAX_MATCH /\ ML <= rr).
      { unfold ML. destruct (Z.ltb_spec (ls_lookahead l0) rr); unfold MIN_MATCH in *; lia. }
      unfold l0 in HML, Ec1a, Ec1b, Ec2a, Ec2b, Ec2c, Hrun. dsimp_all.
      replace (Z.leb MIN_MATCH ML) with true in Estep
        by (symmetry; apply Z.leb_le; lia).
      (* the run's bytes all equal the byte before strstart *)
      assert (Hwin : forall k, 0 <= k < ML -> ls_window (d_ls sf) (ls_strstart (d_ls sf) + k) = pv).
      { intros k Hk.
        destruct (Z_lt_le_dec k 3) as [Hk3|Hk3].
        - assert (Ek : k = 0 \/ k = 1 \/ k = 2) by lia.
          destruct Ek as [-> | [-> | ->]]; [rewrite Z.add_0_r | .. ]; assumption.
        - apply Hrun. lia. }
      assert (Hpv : pv = ls_window (d_ls sf) (ls_strstart (d_ls sf) - 1)) by reflexivity.
      set (l1r := setL_matchstart (ls_strstart (d_ls sf) - 1) (setL_insh hh (setL_matchlen ML (d_ls sa)))).
      destruct (drb_arm1_inv g wbits hbits wrap slid1 Ins1 Ins1 toks sa l1r Hg HIs
                  ltac:(exact HBsf1')
                  ltac:(unfold DfSide; unfold sa; dsimp_all; split; [exact Hmaf | split; [exact Hplf | unfold MIN_MATCH; lia]])
                  ltac:(unfold sa; dsimp_all; exact Havof)
                  ltac:(unfold l1r; dsimp_all; exact (cc_inv _ _ _ HCs))
                  ltac:(intros p Hp; pose proof (cc_hi _ _ _ HCs p Hp); lia)
                  eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold l1r, sa; dsimp_all; exact Hmaf)
                  eq_refl eq_refl
                  ltac:(unfold l1r, sa; dsimp_all; reflexivity)
                  ltac:(right; right; unfold l1r; dsimp_all; lia)
                  ltac:(intros _; reflexivity)
                  ltac:(unfold l1r; dsimp_all; unfold MIN_MATCH, MAX_MATCH in *; lia)
                  ltac:(intros _; unfold l1r, sa; dsimp_all;
                        split; [lia|]; split; [pose proof (wi_slid _ _ _ _ HWa); lia|];
                        split; [unfold MIN_MATCH in *; lia|];
                        intros k Hk;
                        replace (slid1 + (ls_strstart (d_ls sf) - 1) + k)
                          with (slid1 + (ls_strstart (d_ls sf) - 1 + k)) by lia;
                        rewrite <- (wi_win _ _ _ _ HWa (ls_strstart (d_ls sf) - 1 + k)) by (dsimp_all; lia);
                        replace (slid1 + ls_strstart (d_ls sf) + k)
                          with (slid1 + (ls_strstart (d_ls sf) + k)) by lia;
                        rewrite <- (wi_win _ _ _ _ HWa (ls_strstart (d_ls sf) + k)) by (dsimp_all; lia);
                        dsimp_all;
                        rewrite (Hwin k Hk);
                        destruct (Z.eq_dec k 0) as [-> | Hk0];
                        [ rewrite Z.add_0_r; symmetry; exact Hpv
                        | replace (ls_strstart (d_ls sf) - 1 + k) with (ls_strstart (d_ls sf) + (k - 1)) by lia;
                          apply Hwin; lia ])
                  ltac:(apply Z.leb_le; unfold l1r; dsimp_all; lia))
        as (Ins' & toks' & evs & HFor & Hdisj & HSnap & HBsF).
      cbv zeta in HFor, Hdisj, HSnap, HBsF.
      assert (Edist : ls_strstart l1r - ls_matchstart l1r = 1) by (unfold l1r; dsimp_all; lia).
      rewrite Edist in Hdisj, HSnap, HBsF.
      (* D2: the run's distance as the tallied token states it *)
      assert (Edist' : ls_strstart (d_ls sa) - ls_matchstart l1r = 1)
        by (pose proof Essa; unfold l1r; dsimp_all; lia).
      set (tt := tr_tally_dist 1 (ls_matchlen l1r - MIN_MATCH) (dg_sym_end g) (d_ts (setD_ls l1r sa))) in *.
      match type of Estep with
      | context [tr_tally_dist 1 ?A ?B ?C] =>
          assert (Ett : tr_tally_dist 1 A B C = tt) by reflexivity; rewrite Ett in Estep; clear Ett
      end.
      cbv beta iota in Estep.
      match type of Estep with
      | _ = (if _ then _ else DsCont ?X) => set (s3 := X) in *
      end.
      destruct Hdisj as [HNo|HYes].
      * (* no flush *)
        destruct HNo as (Eflag & Eevs & HInv & Edn & Ein & Ela5 & Ess5
                         & Ebs5 & Ebw5 & Eout5 & Eavo5 & HSide5 & Etoks5).
        match type of HInv with DsInv _ _ _ _ _ ?A => rset_back A s3 end.
        rewrite Eflag in Estep, HSnap, HBsF.
        subst evs.
        right. left.
        exists s3, [], slid1, Ins', toks'.
        split; [exact Estep|].
        split; [eexists; eexists; exact HInv|].
        split; [unfold DfSide in *; dsimp_all; exact HSide5|].
        split; [apply Forall_nil|].
        split; [apply Forall_nil|].
        split; [cbn [EvChain]; dsimp_all; repeat split; congruence|].
        split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
        split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
        split; [cbn [EvTile]; dsimp_all; lia|].
        split; [dsimp_all; lia|].
        split; [dsimp_all; rewrite Ein; unfold l1r in Ela5; dsimp_all; unfold MIN_MATCH in *; lia|].
        split.
        { intros Hlv HSn.
          destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & _).
          dsimp_all. split; [exact HS' | apply Forall_nil]. }
        split; [intros _; apply Forall_nil|].
        split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
        (* D2: the run arm tallied a match at distance 1 ([Hmd : 1 <= dg_max_dist g]) *)
        intros Hw.
        split; [|apply Forall_nil].
        rewrite Etoks5. apply Forall_app. split; [exact Hw|].
        constructor; [|apply Forall_nil].
        cbn [WinOkTok]. first [ lia | (unfold l1r in *; dsimp_all; lia) ].
      * (* flush *)
        destruct HYes as (ev & Eflag & Eevs & Elast & Efes & Efst & Efen
                          & Ebs5 & Ebwe & Eoute & Eavoe & HInv & Edn & Ein
                          & Ela5 & Ess5 & HSide5 & Etokse & Etoks0
                          & Htally & Hfloor).
        rewrite Efes in Ebwe, Eoute, Eavoe.
        match type of Efes with _ = ?A => rset_back A s3 end.
        rewrite flush_block_only_ims in HInv, Edn, Ein, Ela5, Ess5, HSide5, Ebs5, HSnap, HBsF.
        rewrite Eflag in Estep, HSnap, HBsF.
        unfold flush_block in Estep. cbv zeta in Estep.
        subst evs.
        destruct (Z.eqb (zs_availout (d_strm (flush_block_only 0 s3))) 0) eqn:Eavo0.
        -- cbn [Z.eqb] in Estep. cbv iota in Estep.
           apply Z.eqb_eq in Eavo0.
           right. right.
           exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
           split; [exact Estep|].
           split; [eexists; eexists; exact HInv|].
           split; [unfold DfSide in *; dsimp_all; exact HSide5|].
           split; [dsimp_all; rewrite Edn; exact HFor|].
           split; [constructor; [exact Elast | apply Forall_nil]|].
           split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_ims; dsimp_all;
                   repeat split; congruence|].
           split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
           split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
           split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; split; lia|].
           split; [exact Eavo0|].
           split.
           { intros Hlv HSn.
             destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & HFe).
             dsimp_all.
             split; [exact HS'|].
             constructor; [|apply Forall_nil].
             apply Forall_inv in HFe. exact HFe. }
           split.
           { intros _.
             constructor; [|apply Forall_nil].
             split; [intros _; exact Htally|]. split; [exact Hfloor|].
             (* D3 (a) (mmap-port): the flushed block ends at most MAX_MATCH past the fill's strstart *)
             intros Hpos.
             eapply ev_span_lt; [exact (Forall_inv HFor) | | exact Hpos].
             rewrite Efes. rewrite ?flush_block_only_ls in Ess5. dsimp_all.
             first [ (unfold MAX_MATCH, MIN_MATCH in *; lia)
                   | (unfold l1r in Ess5; dsimp_all; unfold MAX_MATCH, MIN_MATCH in *; lia) ]. }
           split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
           intros Hw.
           split; [rewrite Etoks0; apply Forall_nil|].
           constructor; [|apply Forall_nil].
           rewrite Etokse. apply Forall_app. split; [exact Hw|].
           constructor; [|apply Forall_nil].
           cbn [WinOkTok]. first [ lia | (unfold l1r in *; dsimp_all; lia) ].
        -- cbv iota in Estep.
           right. left.
           exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
           split; [exact Estep|].
           split; [eexists; eexists; exact HInv|].
           split; [unfold DfSide in *; dsimp_all; exact HSide5|].
           split; [dsimp_all; rewrite Edn; exact HFor|].
           split; [constructor; [exact Elast | apply Forall_nil]|].
           split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_ims; dsimp_all;
                   repeat split; congruence|].
           split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
           split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
           split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; split; lia|].
           split; [apply flush_block_only_avo_nonneg; unfold s3; dsimp_all; lia|].
           split; [dsimp_all; rewrite Ein; unfold l1r in Ela5; dsimp_all; unfold MIN_MATCH in *; lia|].
           split.
           { intros Hlv HSn.
             destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & HFe).
             dsimp_all.
             split; [exact HS'|].
             constructor; [|apply Forall_nil].
             apply Forall_inv in HFe. exact HFe. }
           split.
           { intros _.
             constructor; [|apply Forall_nil].
             split; [intros _; exact Htally|]. split; [exact Hfloor|].
             (* D3 (a) (mmap-port): the flushed block ends at most MAX_MATCH past the fill's strstart *)
             intros Hpos.
             eapply ev_span_lt; [exact (Forall_inv HFor) | | exact Hpos].
             rewrite Efes. rewrite ?flush_block_only_ls in Ess5. dsimp_all.
             first [ (unfold MAX_MATCH, MIN_MATCH in *; lia)
                   | (unfold l1r in Ess5; dsimp_all; unfold MAX_MATCH, MIN_MATCH in *; lia) ]. }
           split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
           intros Hw.
           split; [rewrite Etoks0; apply Forall_nil|].
           constructor; [|apply Forall_nil].
           rewrite Etokse. apply Forall_app. split; [exact Hw|].
           constructor; [|apply Forall_nil].
           cbn [WinOkTok]. first [ lia | (unfold l1r in *; dsimp_all; lia) ].
    + (* ======== LITERAL arm (no run) ======== *)
      cbv beta iota in Estep.
      replace (Z.leb MIN_MATCH (ls_matchlen l0)) with false in Estep by reflexivity.
      cbv beta iota in Estep.
      set (l1 := setL_insh hh (d_ls sa)).
      destruct (dfb_arm2_inv g wbits hbits wrap slid1 Ins1 Ins1 toks sa l1 Hg HIs
                  ltac:(exact HBsf1')
                  ltac:(unfold DfSide; unfold sa; dsimp_all; split; [exact Hmaf | split; [exact Hplf | unfold MIN_MATCH; lia]])
                  ltac:(unfold sa; dsimp_all; exact Hla1)
                  ltac:(unfold sa; dsimp_all; exact Havof)
                  ltac:(unfold l1; dsimp_all; exact (cc_inv _ _ _ HCs))
                  ltac:(intros p Hp; pose proof (cc_hi _ _ _ HCs p Hp); lia)
                  eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold l1, sa; dsimp_all; exact Hmaf)
                  eq_refl eq_refl
                  ltac:(unfold l1, sa; dsimp_all; reflexivity)
                  ltac:(left; reflexivity)
                  ltac:(intros _; reflexivity)
                  ltac:(unfold l1, sa; dsimp_all; unfold MAX_MATCH; lia)
                  ltac:(unfold l1, sa; dsimp_all; reflexivity))
        as (Ins' & toks' & evs & HFor & Hdisj & HSnap & HBsF).
      cbv zeta in HFor, Hdisj, HSnap, HBsF.
      set (tt := tr_tally_lit (ls_window l1 (ls_strstart l1)) (dg_sym_end g) (d_ts (setD_ls l1 sa))) in *.
      match type of Estep with
      | context [tr_tally_lit ?A ?B ?C] =>
          assert (Ett : tr_tally_lit A B C = tt) by reflexivity; rewrite Ett in Estep; clear Ett
      end.
      match type of Estep with
      | _ = (if _ then _ else DsCont ?X) => set (s3 := X) in *
      end.
      destruct Hdisj as [HNo|HYes].
      * (* no flush *)
        destruct HNo as (Eflag & Eevs & HInv & Edn & Ein & Ela5 & Ess5
                         & Ebs5 & Ebw5 & Eout5 & Eavo5 & HSide5 & Etoks5).
        match type of HInv with DsInv _ _ _ _ _ ?A => rset_back A s3 end.
        rewrite Eflag in Estep, HSnap, HBsF.
        subst evs.
        right. left.
        exists s3, [], slid1, Ins', toks'.
        split; [exact Estep|].
        split; [eexists; eexists; exact HInv|].
        split; [unfold DfSide in *; dsimp_all; exact HSide5|].
        split; [apply Forall_nil|].
        split; [apply Forall_nil|].
        split; [cbn [EvChain]; dsimp_all; repeat split; congruence|].
        split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
        split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
        split; [cbn [EvTile]; dsimp_all; lia|].
        split; [dsimp_all; lia|].
        split; [dsimp_all; rewrite Ein; lia|].
        split.
        { intros Hlv HSn.
          destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & _).
          dsimp_all. split; [exact HS' | apply Forall_nil]. }
        split; [intros _; apply Forall_nil|].
        split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
        (* D2: the literal arm tallied a literal *)
        intros Hw.
        split; [rewrite Etoks5; apply Forall_app; split; [exact Hw | constructor; [exact I | apply Forall_nil]]
               | apply Forall_nil].
      * (* flush *)
        destruct HYes as (ev & Eflag & Eevs & Elast & Efes & Efst & Efen
                          & Ebs5 & Ebwe & Eoute & Eavoe & HInv & Edn & Ein
                          & Ela5 & Ess5 & HSide5 & Etokse & Etoks0
                          & Htally & Hfloor).
        rewrite Efes in Ebwe, Eoute, Eavoe.
        match type of Efes with _ = ?A => rset_back A s3 end.
        rewrite flush_block_only_ims in HInv, Edn, Ein, Ela5, Ess5, HSide5, Ebs5, HSnap, HBsF.
        rewrite Eflag in Estep, HSnap, HBsF.
        unfold flush_block in Estep. cbv zeta in Estep.
        subst evs.
        destruct (Z.eqb (zs_availout (d_strm (flush_block_only 0 s3))) 0) eqn:Eavo0.
        -- cbn [Z.eqb] in Estep. cbv iota in Estep.
           apply Z.eqb_eq in Eavo0.
           right. right.
           exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
           split; [exact Estep|].
           split; [eexists; eexists; exact HInv|].
           split; [unfold DfSide in *; dsimp_all; exact HSide5|].
           split; [dsimp_all; rewrite Edn; exact HFor|].
           split; [constructor; [exact Elast | apply Forall_nil]|].
           split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_ims; dsimp_all;
                   repeat split; congruence|].
           split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
           split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
           split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; split; lia|].
           split; [exact Eavo0|].
           split.
           { intros Hlv HSn.
             destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & HFe).
             dsimp_all.
             split; [exact HS'|].
             constructor; [|apply Forall_nil].
             apply Forall_inv in HFe. exact HFe. }
           split.
           { intros _.
             constructor; [|apply Forall_nil].
             split; [intros _; exact Htally|]. split; [exact Hfloor|].
             (* D3 (a) (mmap-port): the flushed block ends at most MAX_MATCH past the fill's strstart *)
             intros Hpos.
             eapply ev_span_lt; [exact (Forall_inv HFor) | | exact Hpos].
             rewrite Efes. rewrite ?flush_block_only_ls in Ess5. dsimp_all.
             first [ (unfold MAX_MATCH, MIN_MATCH in *; lia)
                   | (unfold l1r in Ess5; dsimp_all; unfold MAX_MATCH, MIN_MATCH in *; lia) ]. }
           split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
           intros Hw.
           split; [rewrite Etoks0; apply Forall_nil|].
           constructor; [|apply Forall_nil].
           rewrite Etokse. apply Forall_app. split; [exact Hw | constructor; [exact I | apply Forall_nil]].
        -- cbv iota in Estep.
           right. left.
           exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
           split; [exact Estep|].
           split; [eexists; eexists; exact HInv|].
           split; [unfold DfSide in *; dsimp_all; exact HSide5|].
           split; [dsimp_all; rewrite Edn; exact HFor|].
           split; [constructor; [exact Elast | apply Forall_nil]|].
           split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_ims; dsimp_all;
                   repeat split; congruence|].
           split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
           split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
           split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; split; lia|].
           split; [apply flush_block_only_avo_nonneg; unfold s3; dsimp_all; lia|].
           split; [dsimp_all; rewrite Ein; lia|].
           split.
           { intros Hlv HSn.
             destruct (HSnap Hlv ltac:(unfold sa; dsimp_all; rewrite Ets1; exact HSn)) as (HS' & HFe).
             dsimp_all.
             split; [exact HS'|].
             constructor; [|apply Forall_nil].
             apply Forall_inv in HFe. exact HFe. }
           split.
           { intros _.
             constructor; [|apply Forall_nil].
             split; [intros _; exact Htally|]. split; [exact Hfloor|].
             (* D3 (a) (mmap-port): the flushed block ends at most MAX_MATCH past the fill's strstart *)
             intros Hpos.
             eapply ev_span_lt; [exact (Forall_inv HFor) | | exact Hpos].
             rewrite Efes. rewrite ?flush_block_only_ls in Ess5. dsimp_all.
             first [ (unfold MAX_MATCH, MIN_MATCH in *; lia)
                   | (unfold l1r in Ess5; dsimp_all; unfold MAX_MATCH, MIN_MATCH in *; lia) ]. }
           split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
           intros Hw.
           split; [rewrite Etoks0; apply Forall_nil|].
           constructor; [|apply Forall_nil].
           rewrite Etokse. apply Forall_app. split; [exact Hw | constructor; [exact I | apply Forall_nil]].
Qed.

