(** * Bridge.IRelCallD — J2-M4 (b): the blocks driver between calls, levels 1-9 (            ,           ; WIP)

    [br_blocks_g]: S5's [deflate_blocks] and what deflate() runs after it, against RT's [deflate_run], from any related
    state at Z_NO_FLUSH / Z_FINISH.  The dispatch pairs are IRelCallB's; the trailer is IRelCallF's [m4_trailer], and
    its state is in the PROPOSED [fin_inv] (statement issue (3)).  RT side: a finish_done dispatch leaves room and no
    lookahead ([rt_dispatch_fdone]: the loop only breaks at lookahead 0, and flush_block 1 falls through only with
    room). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import MLz DMatchDefsG MChainW MFill1 MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallCH IRelCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallCF asan_agrees.Bridge.IRelCallCS
  asan_agrees.Bridge.IRelCallE asan_agrees.Bridge.IRelCallF asan_agrees.Bridge.IRelCallB asan_agrees.Bridge.IRelCallRH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrDispatch BrTopDefs BrDFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchIface.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  RT: what a finish_done dispatch leaves                                *)
(* ------------------------------------------------------------------------- *)

Lemma rt_df_step_break : forall f t t', RD.df_step f t = RD.DsBreak t' -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RD.df_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0) eqn:E.
  - injection H as <-. apply andb_true_iff in E. destruct E as [_ E]. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_df_body_nobreak _ _ _ H).
Qed.

Lemma rt_ds_step_break : forall f t t', RD.ds_step f t = RD.DsBreak t' -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RD.ds_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0) eqn:E.
  - injection H as <-. apply andb_true_iff in E. destruct E as [_ E]. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_ds_body_nobreak _ _ _ H).
Qed.

Lemma rt_df_loop_none : forall n f t t', RD.df_loop n f t = (None, t') -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RD.df_loop] in H; [discriminate H|].
  revert H. destruct (RD.df_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H |].
  injection H as <-. exact (rt_df_step_break _ _ _ E).
Qed.

Lemma rt_ds_loop_none : forall n f t t', RD.ds_loop n f t = (None, t') -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RD.ds_loop] in H; [discriminate H|].
  revert H. destruct (RD.ds_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H |].
  injection H as <-. exact (rt_ds_step_break _ _ _ E).
Qed.

Lemma rt_fbo_la : forall last y,
  RD.ls_lookahead (RD.d_ls (RD.flush_block_only last y)) = RD.ls_lookahead (RD.d_ls y).
Proof.
  intros last y. unfold RD.flush_block_only. cbv zeta.
  match goal with |- context [RD.flush_pending ?z] => destruct (rt_flush_pending_frame z) as (_ & _ & _ & _ & F5 & _) end.
  rewrite F5. reflexivity.
Qed.

Lemma rt_tail_fdone : forall e i t t', RD.ds_tail 4 e i t = (RD.FinishDone, t') ->
  RD.ls_lookahead (RD.d_ls t) = 0 ->
  (RD.zs_availout (RD.d_strm t') <> 0 \/ RD.d_wrap t' = 0) /\ RD.ls_lookahead (RD.d_ls t') = 0.   (* [fb14] *)
Proof.
  intros e i t t' H L. unfold RD.ds_tail in H. cbv zeta in H. change (Z.eqb 4 Base.Z_FINISH) with true in H.
  cbv iota in H.
  revert H. destruct (e && negb (RD.ls_matchavail (RD.d_ls t) =? 0)); intros H.
  all: match type of H with context [RD.flush_block 1 ?x] =>
         revert H; destruct (RD.flush_block 1 x) as [[b|] s3] eqn:E; intros H; cbv beta iota in H end.
  all: first
    [ injection H as Eb _; rewrite (rt_flush_block1_some _ _ _ E) in Eb; discriminate Eb
    | injection H as <-;
      unfold RD.flush_block in E; cbv zeta in E;
      match type of E with context [Z.eqb (RD.zs_availout ?a) 0] =>
        revert E; destruct (Z.eqb (RD.zs_availout a) 0) eqn:Ez; intros E end;
      [ (* [fb14] zlib 1.4's arm: no room after the last block, nothing pending and no wrapper *)
        change (Z.eqb 1 0) with false in E; cbv iota in E;
        match type of E with context [if ?c then _ else _] => revert E; destruct c eqn:Ec; intros E end;
        [discriminate E|];
        injection E as <-;
        apply orb_false_iff in Ec; destruct Ec as [_ Ew]; apply negb_false_iff, Z.eqb_eq in Ew;
        split; [right; exact Ew | rewrite rt_fbo_la; exact L]
      | injection E as <-;
        split; [left; apply Z.eqb_neq; exact Ez | rewrite rt_fbo_la; exact L] ] ].
Qed.

Lemma rt_dispatch_fdone_g : forall w m t t', mt_inv_g w m t -> 1 <= RC.dg_level (RD.d_cfg t) ->
  RD.dispatch 4 t = (RD.FinishDone, t') ->
  (RD.zs_availout (RD.d_strm t') <> 0 \/ RD.d_wrap t' = 0) /\ RD.ls_lookahead (RD.d_ls t') = 0.   (* [fb14] *)
Proof.
  intros w m t t' Hmt Hl1 H. pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold RD.dispatch, RC.cfg_func in H.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  revert H.
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota; intros H.
  1-3: revert H; destruct (Z.leb (RC.dg_level (RD.d_cfg t)) 3); intros H;
    [ unfold RD.deflate_fast in H; revert H;
      destruct (RD.df_loop (RD.ds_fuel t) 4 t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as Eb _; pose proof (rt_df_loop_bs (RD.ds_fuel t) 4 t) as L; rewrite E in L; cbn [fst] in L;
        rewrite Eb in L; destruct L as [L|L]; discriminate L
      | exact (rt_tail_fdone _ _ _ _ H (rt_df_loop_none _ _ _ _ E)) ]
    | unfold RD.deflate_slow in H; revert H;
      destruct (RD.ds_loop (RD.ds_fuel t) 4 t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as Eb _; pose proof (rt_ds_loop_bs (RD.ds_fuel t) 4 t) as L; rewrite E in L; cbn [fst] in L;
        rewrite Eb in L; destruct L as [L|L]; discriminate L
      | exact (rt_tail_fdone _ _ _ _ H (rt_ds_loop_none _ _ _ _ E)) ] ].
  - unfold RD.deflate_huff in H. revert H.
    destruct (RD.dh_loop (RD.ds_fuel t) 4 t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as Eb _. pose proof (rt_dh_loop_bs (RD.ds_fuel t) 4 t) as L. rewrite E in L. cbn [fst] in L.
      rewrite Eb in L. destruct L as [L|L]; discriminate L.
    + exact (rt_tail_fdone _ _ _ _ H (rt_dh_loop_none _ _ _ _ E)).
  - unfold RD.deflate_rle in H. revert H.
    destruct (RD.dr_loop (RD.ds_fuel t) 4 t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as Eb _. pose proof (rt_dr_loop_bs (RD.ds_fuel t) 4 t) as L. rewrite E in L. cbn [fst] in L.
      rewrite Eb in L. destruct L as [L|L]; discriminate L.
    + exact (rt_tail_fdone _ _ _ _ H (rt_dr_loop_none _ _ _ _ E)).
Qed.
Theorem br_blocks_g_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  exists code t', RD.deflate_run flush t = RD.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (s5_tail s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush Hfl Hrel Hmt Hem Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  pose proof ((mtg_wrap _ _) _ Hmt) as Hw1.
  unfold s5_tail, SDfl.deflate_blocks, RD.deflate_run.
  destruct Hfl as [-> | ->].
  - (* Z_NO_FLUSH *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla.
    change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_NO_FLUSH Base.Z_NO_FLUSH) with true.
    cbn [negb andb]. rewrite !orb_false_r.
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)) eqn:Ec.
    + (* input or lookahead: the dispatch; at Z_NO_FLUSH it returns need_more *)
      cbv beta iota.
      pose proof ((br_dispatch_g_g w m EP) s t pre_out pre_in Z_NO_FLUSH Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
      pose proof ((br_dispatch_g_b_g w m EP) s t pre_out pre_in Z_NO_FLUSH Hrel Hmt Hem Hl1) as Hb1.
      destruct ((rt_dispatch_bs_g w m) t Hmt Hl1) as [D0 _]. change Base.Z_NO_FLUSH with Z_NO_FLUSH in D0.
      destruct (SDfl.run_compress_func s Z_NO_FLUSH) as [s1 bst] eqn:Er.
      destruct (RD.dispatch Z_NO_FLUSH t) as [bs sa] eqn:Ed.
      cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1, D0. rewrite D0 in Hbs |- *.
      destruct bst; cbn [bs_of] in Hbs; try discriminate Hbs.
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact ((mt_inv_set_lastflush_g w m) sa (-1) Hmt1)| exact (em_core_b_set_last_flush_g s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
    + (* nothing to do: Z_OK, both states unchanged *)
      cbv beta iota. change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true. change (negb (Z.eqb Z_NO_FLUSH Base.Z_FINISH)) with true.
      cbv iota. exists Z_OK, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
      split; [left; exact Hmt| exact (em_core_b_of_g s Hem)].
  - (* Z_FINISH: the dispatch runs unless FINISH_STATE with no input and no lookahead (then: the trailer) *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla, <- Hstat.
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. change (Z.eqb Z_FINISH Base.Z_NO_FLUSH) with false.
    change (DS.ds_status s =? RD.FINISH_STATE) with (DS.ds_status s =? DS.FINISH_STATE).
    cbn [negb andb].
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)
              || negb (DS.ds_status s =? DS.FINISH_STATE)) eqn:Ec.
    2:{ (* FINISH_STATE, no input, no lookahead: the trailer at once *)
      cbv beta iota.
      apply orb_false_iff in Ec. destruct Ec as [Ec Est]. apply orb_false_iff in Ec. destruct Ec as [_ Ela].
      apply negb_false_iff, Z.eqb_eq in Ela. apply negb_false_iff, Z.eqb_eq in Est.
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota. rewrite Hwrap.
      destruct (Z.leb_spec (RD.d_wrap t) 0) as [Wr|Wr]; cbv iota.
      - (* B3, raw (wrap 0): no trailer, Z_STREAM_END, both states unchanged *)
        exists Z_STREAM_END, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
        split; [right; apply fin_inv_g_raw; [exact Hmt | lia | rewrite <- Hstat; exact Est | exact Ela]|].
        exact (em_core_b_of_g s Hem).
      - destruct ((m4_trailer_g w m) s t pre_out pre_in Hrel Hmt Hem ltac:(rewrite <- Hstat; exact Est) Ela
                    ltac:(lia)) as (c & t' & E1 & E2 & E3 & E4 & E5).
        exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5]. }
    cbv beta iota.
    pose proof ((br_dispatch_g_g w m EP) s t pre_out pre_in Z_FINISH Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
    pose proof ((br_dispatch_g_b_g w m EP) s t pre_out pre_in Z_FINISH Hrel Hmt Hem Hl1) as Hb1.
    destruct ((rt_dispatch_bs_g w m) t Hmt Hl1) as [_ D4]. change (RD.dispatch 4 t) with (RD.dispatch Z_FINISH t) in D4.
    destruct (SDfl.run_compress_func s Z_FINISH) as [s1 bst] eqn:Er.
    destruct (RD.dispatch Z_FINISH t) as [bs sa] eqn:Ed.
    cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1, D4.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in D4, Ed |- *.
    + (* need_more *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact ((mt_inv_set_lastflush_g w m) sa (-1) Hmt1)| exact (em_core_b_set_last_flush_g s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
    + (* block_done: not at Z_FINISH *)
      exfalso. exact (D4 eq_refl).
    + (* finish_started: FINISH_STATE, Z_OK *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      assert (Hmt2 : mt_inv_g w m (RD.setD_status RD.FINISH_STATE sa))
        by exact ((mt_inv_g_frame w m) sa (RD.setD_status RD.FINISH_STATE sa) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hmt1).
      pose proof (em_core_b_set_status_g s1 DS.FINISH_STATE Hb1) as Hb2.
      assert (Ea : RD.zs_availout (RD.d_strm (RD.setD_status RD.FINISH_STATE sa))
                   = DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) by exact Ha1.
      rewrite Ea.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel2)|].
        split; [left; exact ((mt_inv_set_lastflush_g w m) _ (-1) Hmt2)| exact (em_core_b_set_last_flush_g _ (-1) Hb2)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel2|]. split; [left; exact Hmt2| exact Hb2].
    + (* finish_done: FINISH_STATE, then the trailer *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      destruct ((rt_dispatch_fdone_g w m) t sa Hmt Hl1 Ed) as ([Ra|Rw0] & Rla).
      2:{ (* [fb14] zlib 1.4's arm: a raw stream (wrap 0) that finished with the output exactly full: FINISH_STATE,
           no trailer, Z_STREAM_END; the S5 state is in em_core_b (no room needed) *)
        pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
        assert (Hmt2 : mt_inv_g w m (RD.setD_status RD.FINISH_STATE sa))
          by exact ((mt_inv_g_frame w m) sa (RD.setD_status RD.FINISH_STATE sa) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hmt1).
        pose proof (em_core_b_set_status_g s1 DS.FINISH_STATE Hb1) as Hb2.
        destruct (dst_rel_geom _ _ _ _ Hrel1) as (_ & _ & Hwrap1 & _).
        change (Z.leb (DS.ds_wrap (DS.set_status s1 DS.FINISH_STATE)) 0) with (Z.leb (DS.ds_wrap s1) 0).
        change (Z.leb (RD.d_wrap (RD.setD_status RD.FINISH_STATE sa)) 0) with (Z.leb (RD.d_wrap sa) 0).
        rewrite Hwrap1.
        change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
        cbv iota.
        destruct (Z.leb_spec (RD.d_wrap sa) 0) as [Wr|Wr]; [cbv iota | exfalso; lia].
        eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|]. split; [exact Hrel2|].
        split; [right; apply fin_inv_g_raw; [exact Hmt2 | cbn [RD.d_wrap RD.setD_status]; lia | reflexivity | exact Rla]|].
        exact Hb2. }
      assert (Hao1 : DS.cs_avail_out (DS.ds_strm s1) <> 0) by (rewrite <- Ha1; exact Ra).
      pose proof (Hem1 Hao1) as He1.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      assert (Hmt2 : mt_inv_g w m (RD.setD_status RD.FINISH_STATE sa))
        by exact ((mt_inv_g_frame w m) sa (RD.setD_status RD.FINISH_STATE sa) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hmt1).
      assert (He2 : em_inv_w (DS.set_status s1 DS.FINISH_STATE)).
      { pose proof He1 as [Hc1 _].
        exact (em_inv_of_b_drained_g _ (em_core_b_set_status_g _ _ (em_core_b_of_g _ He1)) (ecw_pending _ Hc1)). }
      pose proof ((mtg_wrap _ _) _ Hmt1) as Hw1a.
      destruct (dst_rel_geom _ _ _ _ Hrel1) as (_ & _ & Hwrap1 & _).
      change (Z.leb (DS.ds_wrap (DS.set_status s1 DS.FINISH_STATE)) 0) with (Z.leb (DS.ds_wrap s1) 0).
      change (Z.leb (RD.d_wrap (RD.setD_status RD.FINISH_STATE sa)) 0) with (Z.leb (RD.d_wrap sa) 0).
      rewrite Hwrap1.
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota.
      destruct (Z.leb_spec (RD.d_wrap sa) 0) as [Wr|Wr]; cbv iota.
      * (* B3, raw (wrap 0): no trailer, Z_STREAM_END at FINISH_STATE *)
        eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|]. split; [exact Hrel2|].
        split; [right; apply fin_inv_g_raw; [exact Hmt2 | cbn [RD.d_wrap RD.setD_status]; lia | reflexivity | exact Rla]|].
        exact (em_core_b_of_g _ He2).
      * destruct ((m4_trailer_g w m) _ _ pre_out pre_in Hrel2 Hmt2 He2 eq_refl Rla
                    ltac:(cbn [RD.d_wrap RD.setD_status]; lia)) as (c & t' & E1 & E2 & E3 & E4 & E5).
        exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_dispatch_fdone : forall t t', mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) ->
  RD.dispatch 4 t = (RD.FinishDone, t') ->
  (RD.zs_availout (RD.d_strm t') <> 0 \/ RD.d_wrap t' = 0) /\ RD.ls_lookahead (RD.d_ls t') = 0.   (* [fb14] *)
Proof.
  intros. first [ eapply (rt_dispatch_fdone_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dispatch_fdone_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The driver                                                            *)
(* ------------------------------------------------------------------------- *)

Theorem br_blocks_g : forall s t pre_out pre_in flush,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  exists code t', RD.deflate_run flush t = RD.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_tail s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hmt Hem Hl1.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  pose proof (mt_wrap _ Hmt) as Hw1.
  assert (Hw0 : Z.leb (DS.ds_wrap s) 0 = false) by (rewrite Hwrap; destruct Hw1 as [E|E]; rewrite E; reflexivity).
  unfold s5_tail, SDfl.deflate_blocks, RD.deflate_run.
  destruct Hfl as [-> | ->].
  - (* Z_NO_FLUSH *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla.
    change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true. change (Z.eqb Z_NO_FLUSH Base.Z_NO_FLUSH) with true.
    cbn [negb andb]. rewrite !orb_false_r.
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)) eqn:Ec.
    + (* input or lookahead: the dispatch; at Z_NO_FLUSH it returns need_more *)
      cbv beta iota.
      pose proof (br_dispatch_g s t pre_out pre_in Z_NO_FLUSH Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
      pose proof (br_dispatch_g_b s t pre_out pre_in Z_NO_FLUSH Hrel Hmt Hem Hl1) as Hb1.
      destruct (rt_dispatch_bs t Hmt Hl1) as [D0 _]. change Base.Z_NO_FLUSH with Z_NO_FLUSH in D0.
      destruct (SDfl.run_compress_func s Z_NO_FLUSH) as [s1 bst] eqn:Er.
      destruct (RD.dispatch Z_NO_FLUSH t) as [bs sa] eqn:Ed.
      cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1, D0. rewrite D0 in Hbs |- *.
      destruct bst; cbn [bs_of] in Hbs; try discriminate Hbs.
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact (mt_inv_set_lastflush sa (-1) Hmt1)| exact (em_core_b_set_last_flush s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
    + (* nothing to do: Z_OK, both states unchanged *)
      cbv beta iota. change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true. change (negb (Z.eqb Z_NO_FLUSH Base.Z_FINISH)) with true.
      cbv iota. exists Z_OK, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
      split; [left; exact Hmt| exact (em_core_b_of s Hem)].
  - (* Z_FINISH: the dispatch runs unless FINISH_STATE with no input and no lookahead (then: the trailer) *)
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
    assert (Hla : DS.ds_lookahead s = RD.ls_lookahead (RD.d_ls t)).
    { pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
      destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. }
    rewrite <- Hai, Hla, <- Hstat.
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. change (Z.eqb Z_FINISH Base.Z_NO_FLUSH) with false.
    change (DS.ds_status s =? RD.FINISH_STATE) with (DS.ds_status s =? DS.FINISH_STATE).
    cbn [negb andb].
    destruct (negb (Chunk.zlen (RD.zs_in (RD.d_strm t)) =? 0) || negb (RD.ls_lookahead (RD.d_ls t) =? 0)
              || negb (DS.ds_status s =? DS.FINISH_STATE)) eqn:Ec.
    2:{ (* FINISH_STATE, no input, no lookahead: the trailer at once *)
      cbv beta iota.
      apply orb_false_iff in Ec. destruct Ec as [Ec Est]. apply orb_false_iff in Ec. destruct Ec as [_ Ela].
      apply negb_false_iff, Z.eqb_eq in Ela. apply negb_false_iff, Z.eqb_eq in Est.
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota. rewrite Hw0. replace (Z.leb (RD.d_wrap t) 0) with false by (destruct Hw1 as [E|E]; rewrite E; reflexivity). cbv iota.
      destruct (m4_trailer s t pre_out pre_in Hrel Hmt Hem ltac:(rewrite <- Hstat; exact Est) Ela)
        as (c & t' & E1 & E2 & E3 & E4 & E5).
      exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5]. }
    cbv beta iota.
    pose proof (br_dispatch_g s t pre_out pre_in Z_FINISH Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
    pose proof (br_dispatch_g_b s t pre_out pre_in Z_FINISH Hrel Hmt Hem Hl1) as Hb1.
    destruct (rt_dispatch_bs t Hmt Hl1) as [_ D4]. change (RD.dispatch 4 t) with (RD.dispatch Z_FINISH t) in D4.
    destruct (SDfl.run_compress_func s Z_FINISH) as [s1 bst] eqn:Er.
    destruct (RD.dispatch Z_FINISH t) as [bs sa] eqn:Ed.
    cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1, D4.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in D4, Ed |- *.
    + (* need_more *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      rewrite Ha1.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm s1)) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
        split; [left; exact (mt_inv_set_lastflush sa (-1) Hmt1)| exact (em_core_b_set_last_flush s1 (-1) Hb1)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
    + (* block_done: not at Z_FINISH *)
      exfalso. exact (D4 eq_refl).
    + (* finish_started: FINISH_STATE, Z_OK *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      assert (Hmt2 : mt_inv (RD.setD_status RD.FINISH_STATE sa))
        by exact (mt_inv_frame sa (RD.setD_status RD.FINISH_STATE sa) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hmt1).
      pose proof (em_core_b_set_status s1 DS.FINISH_STATE Hb1) as Hb2.
      assert (Ea : RD.zs_availout (RD.d_strm (RD.setD_status RD.FINISH_STATE sa))
                   = DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) by exact Ha1.
      rewrite Ea.
      destruct (Z.eqb (DS.cs_avail_out (DS.ds_strm (DS.set_status s1 DS.FINISH_STATE))) 0) eqn:Ez.
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel2)|].
        split; [left; exact (mt_inv_set_lastflush _ (-1) Hmt2)| exact (em_core_b_set_last_flush _ (-1) Hb2)].
      * eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
        split; [exact Hrel2|]. split; [left; exact Hmt2| exact Hb2].
    + (* finish_done: FINISH_STATE, then the trailer *)
      cbv zeta. cbn [DL.block_state_eqb orb andb negb]. cbv iota.
      destruct (rt_dispatch_fdone t sa Hmt Hl1 Ed) as ([Ra|Rw0] & Rla).
      2:{ (* [fb14] zlib 1.4's arm needs wrap 0; this world's streams carry a wrapper (mt_wrap) *)
        exfalso. destruct (mt_wrap _ Hmt1) as [Ew|Ew]; rewrite Ew in Rw0; discriminate Rw0. }
      assert (Hao1 : DS.cs_avail_out (DS.ds_strm s1) <> 0) by (rewrite <- Ha1; exact Ra).
      pose proof (Hem1 Hao1) as He1.
      pose proof (dst_rel_set_status s1 sa pre_out pre_in DS.FINISH_STATE RD.FINISH_STATE eq_refl Hrel1) as Hrel2.
      assert (Hmt2 : mt_inv (RD.setD_status RD.FINISH_STATE sa))
        by exact (mt_inv_frame sa (RD.setD_status RD.FINISH_STATE sa) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hmt1).
      assert (He2 : em_inv (DS.set_status s1 DS.FINISH_STATE)).
      { pose proof He1 as [Hc1 _].
        exact (em_inv_of_b_drained _ (em_core_b_set_status _ _ (em_core_b_of _ He1)) (ec_pending _ Hc1)). }
      pose proof (mt_wrap _ Hmt1) as Hw1a.
      destruct (dst_rel_geom _ _ _ _ Hrel1) as (_ & _ & Hwrap1 & _).
      assert (Ew5 : Z.leb (DS.ds_wrap (DS.set_status s1 DS.FINISH_STATE)) 0 = false)
        by (change (Z.leb (DS.ds_wrap s1) 0 = false); rewrite Hwrap1; destruct Hw1a as [E|E]; rewrite E; reflexivity).
      assert (Ewr : Z.leb (RD.d_wrap (RD.setD_status RD.FINISH_STATE sa)) 0 = false) by (change (Z.leb (RD.d_wrap sa) 0 = false); destruct Hw1a as [E|E]; rewrite E; reflexivity).
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. change (negb (Z.eqb Z_FINISH Base.Z_FINISH)) with false.
      cbv iota.
      rewrite Ew5, Ewr. cbv iota.
      destruct (m4_trailer _ _ pre_out pre_in Hrel2 Hmt2 He2 eq_refl Rla) as (c & t' & E1 & E2 & E3 & E4 & E5).
      exists c, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [right; exact E4 | exact E5].
Qed.
