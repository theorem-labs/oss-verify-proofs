(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * DhStep — the deflate_huff walk, one [dh_step] trip at [Z_FINISH] (J2-S2).

    OWNER:              (J2-S2,           ;            the RT half first, D16 held for T1-ii).

    Mirror of DfStep.df_step_finish with ONE body arm (deflate_huff emits the literal at [strstart] every trip) and
    the fill guard [lookahead = 0].  The literal arm is DfArm2.dfb_arm2_inv itself, applied at
      [sa := the post-fill state with ins_h := h and match_length := 0]   (DsInv holds there: DsInvH's witness),
      [l1 := d_ls sa with ins_h := h3 window strstart]                 (the arm's insert_string premise),
    and its results are read back on the real states, which differ from the arm's only in [ins_h]
    (DhPre.flush_block_only_insh).  The invariant is DhPre.DsInvH (DsInv up to ins_h): deflate_huff never rolls
    ins_h, so SyncOK is only kept at short lookahead.

    TRUST BOUNDARY: pure Gallina. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.ZRTreeState Core.DfArm
  Core.DfArm2 Core.DhPre Core.SwLit Core.SwEntry.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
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
       setL_prevlen setL_matchstart setL_blockstart
       fst snd].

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
       setL_prevlen setL_matchstart setL_blockstart
       fst snd] in *.

(** DsInvH's projections that do not read ins_h. *)
Lemma dsinvh_win : forall g wrap slid Ins toks s,
  DsInvH g wrap slid Ins toks s -> WinInv g slid (d_ls s) (d_strm s).
Proof.
  intros g wrap slid Ins toks s [h H]. pose proof (di_win _ _ _ _ _ _ H) as HW.
  destruct HW. constructor; dsimp_all; assumption.
Qed.

Lemma dsinvh_cfg : forall g wrap slid Ins toks s, DsInvH g wrap slid Ins toks s -> d_cfg s = g.
Proof. intros g wrap slid Ins toks s [h H]. exact (di_cfg _ _ _ _ _ _ H). Qed.

Lemma dsinvh_wrap : forall g wrap slid Ins toks s, DsInvH g wrap slid Ins toks s -> d_wrap s = wrap.
Proof. intros g wrap slid Ins toks s [h H]. exact (di_wrap _ _ _ _ _ _ H). Qed.

(** The fill, either branch. *)
Lemma dh_fill_pres : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  exists slid1 Ins1,
    DsInvH g wrap slid1 Ins1 toks (dh_fill s)
    /\ StepPres g slid slid1 (d_ls s) (d_ls (dh_fill s)) (d_strm s) (d_strm (dh_fill s))
    /\ d_ts (dh_fill s) = d_ts s
    /\ d_cfg (dh_fill s) = d_cfg s
    /\ d_wrap (dh_fill s) = d_wrap s.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HIh.
  unfold dh_fill. destruct (dh_need s) eqn:Eneed.
  - assert (HI : DsInv g wrap slid Ins toks s).
    { apply dsinv_of_dsinvh_short; [exact HIh|].
      unfold dh_need in Eneed. apply Z.eqb_eq in Eneed. rewrite Eneed. unfold MIN_MATCH. lia. }
    destruct (dsinv_fill_if true g wbits hbits wrap slid Ins toks s Hg HI)
      as (slid1 & Ins1 & HI1 & HP1 & Ets1 & Estat1 & Ecfg1 & Ewrap1).
    exists slid1, Ins1.
    split; [apply dsinvh_of_dsinv; exact HI1|].
    split; [exact HP1|].
    split; [exact Ets1|]. split; [exact Ecfg1 | exact Ewrap1].
  - unfold fill_if. exists slid, Ins.
    split; [exact HIh|].
    split; [apply steppres_refl; exact (dsinvh_win _ _ _ _ _ _ HIh)|].
    repeat split.
Qed.

Theorem dh_step_finish : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInvH g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  (* BREAK: input drained *)
  (exists s' slid' Ins',
      dh_step Z_FINISH s = DsBreak s'
      /\ DsInvH g wrap slid' Ins' toks s'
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
      (* D3 (a) huff (g-residue, mmap-port       ): the break follows a fill, which leaves room for the lookahead *)
      /\ ls_strstart (d_ls s') + MIN_LOOKAHEAD <= 2 * dg_w_size g)
  \/ (* CONT *)
  (exists s' evs slid' Ins' toks',
      dh_step Z_FINISH s = DsCont s'
      /\ DsInvH g wrap slid' Ins' toks' s'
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
               dg_max_dist g < fe_end ev - fe_start ev)) evs)
      /\ BsFloor g s'
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
      (* D3 (a) huff (g-residue): the queue and every flushed block hold only literals *)
      /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall (fun ev => Forall LitTok (fe_toks ev)) evs))
  \/ (* RET: avail_out exhausted at a flush *)
  (exists s' evs slid' Ins' toks',
      dh_step Z_FINISH s = DsRet NeedMore s'
      /\ DsInvH g wrap slid' Ins' toks' s'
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
               dg_max_dist g < fe_end ev - fe_start ev)) evs)
      /\ BsFloor g s'
      /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
          Forall (WinOkTok (dg_max_dist g)) toks'
          /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
      (* D3 (a) huff (g-residue): the queue and every flushed block hold only literals *)
      /\ (Forall LitTok toks -> Forall LitTok toks' /\ Forall (fun ev => Forall LitTok (fe_toks ev)) evs)).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HIh HBsf HSide Havo.
  (* ---- the fill ---- *)
  destruct (dh_fill_pres g wbits hbits wrap slid Ins toks s Hg HIh)
    as (slid1 & Ins1 & HIh1 & HP1 & Ets1 & Ecfg1 & Ewrap1).
  set (sf := dh_fill s) in *.
  pose proof (sp_out _ _ _ _ _ _ _ HP1) as Eout1.
  pose proof (sp_avout _ _ _ _ _ _ _ HP1) as Eavo1.
  pose proof (sp_cons _ _ _ _ _ _ _ HP1) as Econs1.
  destruct (sp_donex _ _ _ _ _ _ _ HP1) as (nd1 & Ednx1).
  pose proof (sp_ss _ _ _ _ _ _ _ HP1) as Ess1.
  pose proof (sp_bs _ _ _ _ _ _ _ HP1) as Ebs1.
  pose proof (sp_ma _ _ _ _ _ _ _ HP1) as Ema1.
  pose proof (sp_pl _ _ _ _ _ _ _ HP1) as Epl1.
  pose proof (sp_ml _ _ _ _ _ _ _ HP1) as Emlf1.
  pose proof (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HIh1)) as Hla1'.
  assert (Havof : 0 <= zs_availout (d_strm sf)) by lia.
  assert (HBsf1 : BsFloor g sf)
    by (exact (bsfloor_steppres _ _ _ _ _ _ _ HP1 HBsf)).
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
    pose proof (wi_done _ _ _ _ (dsinvh_win _ _ _ _ _ _ HIh)) as Hd0.
    pose proof (wi_done _ _ _ _ (dsinvh_win _ _ _ _ _ _ HIh1)) as Hd1.
    lia. }
  (* ---- the top of the trip ---- *)
  destruct (dh_need s && dh_need sf) eqn:Ebrk.
  - (* BREAK *)
    left.
    pose proof Ebrk as Ebrk'.
    apply andb_true_iff in Ebrk'. destruct Ebrk' as [Eneed Eneedf].
    unfold dh_need in Eneed, Eneedf. apply Z.eqb_eq in Eneed, Eneedf.
    exists sf, slid1, Ins1.
    split.
    { unfold dh_step. fold sf. rewrite Ebrk.
      replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity. reflexivity. }
    assert (HI : DsInv g wrap slid Ins toks s)
      by (apply dsinv_of_dsinvh_short; [exact HIh | rewrite Eneed; unfold MIN_MATCH; lia]).
    pose proof (dh_fill_drain g wbits hbits wrap slid Ins toks s Hg HI Eneed Eneedf) as Hdrain.
    assert (Hent : ls_strstart (d_ls sf) + MIN_LOOKAHEAD <= 2 * dg_w_size g).
    { pose proof (dsinvh_win _ _ _ _ _ _ HIh) as HW0.
      pose proof (wi_room _ _ _ _ HW0). pose proof (wi_wsize _ _ _ _ HW0). pose proof (wi_la _ _ _ _ HW0).
      pose proof (dsinvh_cfg _ _ _ _ _ _ HIh) as Ec0.
      assert (Esf : sf = fill_if true s) by (unfold sf, dh_fill, dh_need; rewrite Eneed; reflexivity).
      rewrite Esf, <- Ec0. apply SwEntry.fill_true_entry; [rewrite Ec0; exact (g2_geom _ _ _ Hg) | rewrite Ec0; lia]. }
    repeat apply conj; try assumption.
    all: first [ (exists nd1; exact Ednx1) | (rewrite Ets1; reflexivity) | exact Hdrain | exact HSidef
               | exact (proj1 HSidef) | exact (proj1 (proj2 HSidef)) | exact (proj2 (proj2 HSidef))
               | exact HBsf1 | exact HIh1 | lia ].
  - (* the body runs *)
    assert (Estep : dh_step Z_FINISH s = dh_body Z_FINISH sf).
    { unfold dh_step. fold sf. rewrite Ebrk. reflexivity. }
    assert (Hla1 : 1 <= ls_lookahead (d_ls sf)).
    { apply andb_false_iff in Ebrk.
      destruct Ebrk as [Eneed|Eneedf].
      - unfold dh_need in Eneed. apply Z.eqb_neq in Eneed.
        pose proof (sp_lagrow _ _ _ _ _ _ _ HP1).
        pose proof (wi_la _ _ _ _ (dsinvh_win _ _ _ _ _ _ HIh)). lia.
      - unfold dh_need in Eneedf. apply Z.eqb_neq in Eneedf. lia. }
    destruct HIh1 as (h & HIa).
    (* the arm's state: ins_h := h, match_length := 0 *)
    set (sa := setD_ls (setL_matchlen 0 (setL_insh h (d_ls sf))) sf).
    assert (HIs : DsInv g wrap slid1 Ins1 toks sa) by exact (dsinv_ml0 _ _ _ _ _ _ HIa).
    pose proof (di_chain _ _ _ _ _ _ HIs) as HCs.
    assert (Ecfgf : d_cfg sf = g) by exact (di_cfg _ _ _ _ _ _ HIa).
    assert (Etsa : d_ts sa = d_ts s) by (unfold sa; dsimp; exact Ets1).
    assert (Estra : d_strm sa = d_strm sf) by reflexivity.
    assert (Ebsa : ls_blockstart (d_ls sa) = ls_blockstart (d_ls sf)) by reflexivity.
    assert (Essa : ls_strstart (d_ls sa) = ls_strstart (d_ls sf)) by reflexivity.
    assert (Elaa : ls_lookahead (d_ls sa) = ls_lookahead (d_ls sf)) by reflexivity.
    assert (Ezina : zlen (zs_in (d_strm sa)) = zlen (zs_in (d_strm sf))) by reflexivity.
    assert (Eavoa : zs_availout (d_strm sa) = zs_availout (d_strm sf)) by reflexivity.
    set (hh := h3 g (ls_window (d_ls sf)) (ls_strstart (d_ls sf))).
    set (l1 := setL_insh hh (d_ls sa)).
    destruct HSidef as (Hmaf & Hplf & Hmlf).
    destruct (dfb_arm2_inv g wbits hbits wrap slid1 Ins1 Ins1 toks sa l1 Hg HIs
                ltac:(exact HBsf1)
                ltac:(unfold DfSide; unfold sa; dsimp; split; [exact Hmaf | split; [exact Hplf | unfold MIN_MATCH; lia]])
                ltac:(unfold sa; dsimp; exact Hla1)
                ltac:(unfold sa; dsimp; exact Havof)
                ltac:(unfold l1; dsimp; exact (cc_inv _ _ _ HCs))
                ltac:(intros p Hp; pose proof (cc_hi _ _ _ HCs p Hp); lia)
                eq_refl eq_refl eq_refl eq_refl
                ltac:(unfold l1, sa; dsimp; exact Hmaf)
                eq_refl eq_refl
                ltac:(unfold l1, sa; dsimp; reflexivity)
                ltac:(left; reflexivity)
                ltac:(intros _; reflexivity)
                ltac:(unfold l1, sa; dsimp; unfold MAX_MATCH; lia)
                ltac:(unfold l1, sa; dsimp; reflexivity))
      as (Ins' & toks' & evs & HFor & Hdisj & HSnap & HBsF).
    cbv zeta in HFor, Hdisj, HSnap, HBsF.
    (* the real body, read as the arm's run up to ins_h *)
    unfold dh_body in Estep. cbv zeta in Estep.
    rewrite Ecfgf in Estep.
    set (tt := tr_tally_lit (ls_window l1 (ls_strstart l1)) (dg_sym_end g) (d_ts (setD_ls l1 sa))) in *.
    assert (Ett : tr_tally_lit (ls_window (setL_matchlen 0 (d_ls sf)) (ls_strstart (setL_matchlen 0 (d_ls sf))))
                    (dg_sym_end g) (d_ts sf) = tt) by reflexivity.
    rewrite Ett in Estep.
    set (s3 := setD_ls (setL_strstart (ls_strstart (setL_matchlen 0 (d_ls sf)) + 1)
                         (setL_lookahead (ls_lookahead (setL_matchlen 0 (d_ls sf)) - 1)
                            (setL_matchlen 0 (d_ls sf))))
                       (setD_ts (snd tt) sf)) in *.
    assert (E3a : setD_ls (setL_strstart (ls_strstart l1 + 1) (setL_lookahead (ls_lookahead l1 - 1) l1))
                    (setD_ts (snd tt) (setD_ls l1 sa))
                  = setD_ls (setL_insh hh (d_ls s3)) s3) by reflexivity.
    rewrite E3a in Hdisj, HSnap, HBsF.
    destruct Hdisj as [HNo|HYes].
    + (* no flush: DsCont s3 *)
      destruct HNo as (Eflag & Eevs & HInv & Edn & Ein & Ela5 & Ess5
                       & Ebs5 & Ebw5 & Eout5 & Eavo5 & HSide5 & Etoks5).
      rewrite Eflag in Estep.
      subst evs.
      right. left.
      exists s3, [], slid1, Ins', toks'.
      split; [exact Estep|].
      split; [exists hh; exact HInv|].
      split; [unfold DfSide in *; dsimp_all; exact HSide5|].
      split; [apply Forall_nil|].
      split; [apply Forall_nil|].
      split; [cbn [EvChain]; dsimp_all; repeat split; congruence|].
      split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
      split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
      split; [cbn [EvTile]; dsimp_all; rewrite Ebs5; lia|].
      split; [dsimp_all; rewrite Eavo5; lia|].
      split; [dsimp_all; rewrite Ein, Ela5; lia|].
      split.
      { intros Hlv HSn.
        destruct (HSnap Hlv ltac:(unfold sa; dsimp; rewrite Ets1; exact HSn)) as (HS' & _).
        rewrite Eflag in HS'.
        split; [exact HS' | apply Forall_nil]. }
      split; [intros _; apply Forall_nil|].
      split; [rewrite Eflag in HBsF; exact HBsF|].
      (* D2: the trip tallied one literal; D3 (a): and it is a literal *)
      split; intros Hw;
        (split; [rewrite Etoks5; apply Forall_app; split; [exact Hw | constructor; [exact I | apply Forall_nil]]
                | apply Forall_nil]).
    + (* flush *)
      destruct HYes as (ev & Eflag & Eevs & Elast & Efes & Efst & Efen
                        & Ebs5 & Ebwe & Eoute & Eavoe & HInv & Edn & Ein
                        & Ela5 & Ess5 & HSide5 & Etokse & Etoks0
                        & Htally & Hfloor).
      rewrite Eflag in Estep.
      unfold flush_block in Estep. cbv zeta in Estep.
      rewrite Efes in Ebwe, Eoute, Eavoe.
      rewrite flush_block_only_insh in HInv, Edn, Ein, Ela5, Ess5, HSide5, Ebs5.
      rewrite Eflag, flush_block_only_insh in HSnap, HBsF.
      subst evs.
      destruct (Z.eqb (zs_availout (d_strm (flush_block_only 0 s3))) 0)
        eqn:Eavo0.
      * (* DsRet NeedMore *)
        cbn [Z.eqb] in Estep. cbv iota in Estep.
        apply Z.eqb_eq in Eavo0.
        right. right.
        exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
        split; [exact Estep|].
        split; [exists hh; exact HInv|].
        split; [unfold DfSide in *; dsimp_all; exact HSide5|].
        split; [dsimp_all; rewrite Edn; exact HFor|].
        split; [constructor; [exact Elast | apply Forall_nil]|].
        split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_insh; dsimp_all;
                dsimp; repeat split; congruence|].
        split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
        split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
        split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; rewrite Ebs5; split; lia|].
        split; [exact Eavo0|].
        split.
        { intros Hlv HSn.
          destruct (HSnap Hlv ltac:(unfold sa; dsimp; rewrite Ets1; exact HSn)) as (HS' & HFe).
          dsimp_all.
          split; [exact HS'|].
          constructor; [|apply Forall_nil].
          apply Forall_inv in HFe. exact HFe. }
        split.
        { intros _.
          constructor; [|apply Forall_nil].
          split; [intros _; exact Htally | exact Hfloor]. }
        split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
        (* D2: the flushed block ends with the trip's literal; the queue restarts empty (D3 (a): the same for
           literals) *)
        split; intros Hw;
          (split; [rewrite Etoks0; apply Forall_nil|];
           constructor; [|apply Forall_nil];
           rewrite Etokse; apply Forall_app; split; [exact Hw | constructor; [exact I | apply Forall_nil]]).
      * (* DsCont *)
        cbv iota in Estep.
        right. left.
        exists (flush_block_only 0 s3), [ev], slid1, Ins', toks'.
        split; [exact Estep|].
        split; [exists hh; exact HInv|].
        split; [unfold DfSide in *; dsimp_all; exact HSide5|].
        split; [dsimp_all; rewrite Edn; exact HFor|].
        split; [constructor; [exact Elast | apply Forall_nil]|].
        split; [cbn [EvChain]; rewrite Elast, Efes, flush_block_only_insh; dsimp_all;
                dsimp; repeat split; congruence|].
        split; [exists nd1; dsimp_all; rewrite Edn; exact Ednx1|].
        split; [dsimp_all; rewrite Edn, Ein; exact Econs1|].
        split; [cbn [EvTile]; rewrite Efst, Efen; dsimp_all; rewrite Ebs5; split; lia|].
        split; [apply flush_block_only_avo_nonneg; unfold s3; dsimp; lia|].
        split; [dsimp_all; rewrite Ein, Ela5; lia|].
        split.
        { intros Hlv HSn.
          destruct (HSnap Hlv ltac:(unfold sa; dsimp; rewrite Ets1; exact HSn)) as (HS' & HFe).
          dsimp_all.
          split; [exact HS'|].
          constructor; [|apply Forall_nil].
          apply Forall_inv in HFe. exact HFe. }
        split.
        { intros _.
          constructor; [|apply Forall_nil].
          split; [intros _; exact Htally | exact Hfloor]. }
        split; [unfold BsFloor in *; dsimp_all; exact HBsF|].
        split; intros Hw;
          (split; [rewrite Etoks0; apply Forall_nil|];
           constructor; [|apply Forall_nil];
           rewrite Etokse; apply Forall_app; split; [exact Hw | constructor; [exact I | apply Forall_nil]]).
Qed.

