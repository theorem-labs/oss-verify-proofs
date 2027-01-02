(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallCS — J2-M4 (c), the slow (lazy) loop: [em_core_b] on every exit (            ,           ;
      WIP)

    [DMatch.MLazy4.m_slow_B] / [MLazy5.m_slow_step] / [MLazy6]'s loop, tail and [m_deflate_slow] with one more fact:
    the state at each [LRet] / [Some bs] exit is in [IRelCall.em_core_b], whatever room is left.  The originals are
    untouched; these lemmas restate only what is new. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MLazy2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallCF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7
  Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** A strstart / lookahead store keeps [em_core_b] (neither is a field em_core reads). *)
(** A strstart / lookahead store keeps [em_core_b_w] (neither is a field em_core_w reads). *)
Lemma em_core_b_ss_la_g : forall u a b, em_core_b_w u -> em_core_b_w (ubsan_halts.Z.DeflateState.set_lookahead
  (ubsan_halts.Z.DeflateState.set_strstart u a) b).
Proof.
  intros u a b [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_ss_la : forall u a b, em_core_b u -> em_core_b (ubsan_halts.Z.DeflateState.set_lookahead
  (ubsan_halts.Z.DeflateState.set_strstart u a) b).
Proof.
  intros u a b B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_ss_la_g u a b (em_core_b_to_w u B)).
Qed.

(* A Local copy of DMatchIfaceG's Ltac cfg_for (its merged home is not imported here). *)
Local Ltac cfg_for w m t :=
  first [ match goal with Hm : mt_inv_g w m ?p |- _ => exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : rt_frame ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ F); exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : emit_facts ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ (ef_frame _ _ F)); exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : trip_facts ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ (tf_frame _ _ F)); exact ((m_cfg_facts_g w m) p Hm) end ].
(* A Local copy of DMatchIfaceG's Ltac lbs_auto (its merged home is not imported here). *)
Local Ltac lbs_auto :=
  match goal with |- _ <= ubsan_halts.Z.DeflateState.ds_lit_bufsize ?s =>
    match goal with H : dst_rel s ?t _ _ |- _ =>
      match goal with Hm : mt_inv_g ?w ?m _ |- _ =>
        rewrite (lbs_of_dst_g w m _ _ _ _ H ltac:(cfg_for w m t)); lia
      end
    end
  end.
Lemma m_slow_B_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s2 p0 po pi,
  dst_rel s2 (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0) po pi -> em_inv_w s2 -> mt_inv_g gw gm p0 ->
  RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) <> 0 ->
  em_core_b_w (s5_slow_B_state s2).
Proof.
  intros gw gm EP s2 p0 po pi Hd1 He1 Hm Hma2.
  pose proof ((mtg_ma _ _) p0 Hm) as Hma0. pose proof ((mt_ws_g gw gm) p0 Hm) as Hws.
  destruct ((rt_ds_l2_facts_g gw gm) p0 Hm) as (Fw & Fss & Fla & Fbs & Fhw & Fma & Fins & Fws & Fpl & Fpm & Fml & Fms).
  set (l2 := RiskIface.ds_l2 p0) in *.
  assert (Hss1 : 1 <= RtDeflate14.ls_strstart l2) by (rewrite Fss; destruct Hma0 as [M|[M1 M2]]; [rewrite Fma in Hma2;
    lia | exact M2]).
  pose proof (RiskIface.mi_room _ ((mtg_ms _ _) p0 Hm)) as Hrm. pose proof (RiskIface.mi_look _ ((mtg_ms _ _) p0 Hm)) as
    Hlk.
  rewrite Hws in Hrm.
  pose proof Hd1 as (_ & Hl1 & _).
  pose proof (lzr_ss _ _ Hl1) as Ess. pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ess, Hrw. rewrite Fws, Hws in Hrw.
  assert (Ew : arr_get (ubsan_halts.Z.DeflateState.ds_window s2) (ubsan_halts.Z.DeflateState.ds_strstart s2 - 1) =
    RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1))
    by (rewrite Ess; apply Hrw; rewrite Fss in *; lia).
  unfold s5_slow_B_state. cbv zeta.
  rewrite Ew.
  destruct ((ep_lit _ EP) s2 (RtDeflate14.setD_ls l2 p0) po pi (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 -
    1)) Hd1 He1 ltac:(lbs_auto))
    as (T1 & T2 & T3 & T4).
  cbn [RtDeflate14.d_cfg RtDeflate14.d_ts RtDeflate14.setD_ls] in T1, T2, T3, T4.
  destruct (ubsan_halts.Z.Trees.tr_tally_lit s2 (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1))) as [st bf]
    eqn:ET.
  destruct (PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window l2 (RtDeflate14.ls_strstart l2 - 1)) (Chunk.dg_sym_end
    (RtDeflate14.d_cfg p0)) (RtDeflate14.d_ts p0))
    as [bf' ts'] eqn:ER.
  cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
  destruct bf.
  - assert (Hfb : fb_lz (RtDeflate14.setD_ts ts' (RtDeflate14.setD_ls l2 p0))).
    { apply (fb_lz_frame p0); [exact ((m_fb_lz_g gw gm) p0 Hm) | reflexivity | | | | |]; cbn [RtDeflate14.d_ls
      RtDeflate14.setD_ls RtDeflate14.setD_ts];
        assumption. }
    exact (em_core_b_ss_la_g _ _ _ ((ep_fbo_b _ EP) st _ po pi 0 T1 T3 ltac:(lbs_auto) Hfb ltac:(lia))).
  - exact (em_core_b_ss_la_g _ _ _ (em_core_b_of_g st (T4 eq_refl))).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_slow_B_b : forall s2 p0 po pi,
  dst_rel s2 (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0) po pi -> em_inv s2 -> mt_inv p0 ->
  RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0) <> 0 ->
  em_core_b (s5_slow_B_state s2).
Proof.
  intros s2 p0 po pi Hd He Hm Hma.
  destruct (m_slow_B s2 p0 po pi Hd He Hm Hma) as (D & _).
  apply em_core_b_of_w;
    [|exact (m_slow_B_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s2 p0 po pi Hd (em_inv_w_of s2 He) (mt_inv_to_g p0 Hm) Hma)].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _). rewrite Glb.
  assert (Ec : RtDeflate14.d_cfg (rt_slow_B_state (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)) = RtDeflate14.d_cfg
    p0).
  { unfold rt_slow_B_state. cbv zeta.
    match goal with |- context [if fst ?x then _ else _] => destruct (fst x) end;
      cbn [RtDeflate14.d_cfg RtDeflate14.setD_ls]; [rewrite RtParamsFacts.cf_fbo|]; reflexivity. }
  rewrite Ec, (cf_lit_bufsize _ (m_cfg_facts _ Hm)). lia.
Qed.

Theorem m_slow_step_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  match ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b_w s'
    | _ => True end.
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  destruct ((m_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  pose proof (RiskIface.ms_ds_step flush t ((mtg_ms _ _) t Hm) ((mtg_slow _ _) t Hm ltac:(lia))) as [Rs1 Rs2].
  rewrite m_s5_slow_body_shape. unfold RtDeflate14.ds_step in *. change Base.Z_NO_FLUSH with 0 in *.
  set (p0 := RtDeflate14.ds_fill t) in *.
  assert (Ecfg : RtDeflate14.d_cfg p0 = RtDeflate14.d_cfg t) by (subst p0; apply ds_fill_cfg).
  destruct (s5_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I |].
    exact (em_core_b_of_g s' E3).
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2 in *. rewrite m_rt_ds_body_shape in *.
    assert (Hlev' : 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) <= 9) by (rewrite Ecfg; exact Hlev).
    destruct ((m_slow_l2_g gw gm) s' p0 po pi E1 E2 E4 ltac:(lia)) as [L1 L2].
    pose proof (m_lz_step s' (s5_slow_l2 s') p0 (RiskIface.ds_l2 p0) po pi E1 L2 L1) as Hd1.
    assert (He1 : em_inv_w (s5_slow_l2 s')) by (exact (em_inv_w_frame s' _ (MFill2.m_em_of_nonlz _ _ L2) E3)).
    set (s2 := s5_slow_l2 s') in *.
    pose proof Hd1 as (_ & Hl1 & _).
    pose proof (lzr_pl _ _ Hl1) as Epl. pose proof (lzr_ml _ _ Hl1) as Eml. pose proof (lzr_ma _ _ Hl1) as Ema.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Epl, Eml, Ema.
    unfold s5_slow_emit in *. cbv zeta in *. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in *.
    rewrite Epl, Eml, Ema. change ubsan_halts.Z.DeflateState.MIN_MATCH with Chunk.MIN_MATCH.
    destruct ((Chunk.MIN_MATCH <=? RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0))
              && (RtDeflate14.ls_matchlen (RiskIface.ds_l2 p0) <=? RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0))) eqn:EA.
    + (* branch A: a flush leaves the flush pair's state *)
      apply andb_prop in EA as [EA1 EA2]. apply Z.leb_le in EA1, EA2.
      destruct ((m_slow_A_g gw gm EP) s2 p0 po pi Hd1 He1 E2 Hlev' Hla1 EA1 EA2) as (X1 & X2 & X3 & X4).
      pose proof ((rt_slow_A_facts_g gw gm) p0 E2 ltac:(lia) Hla1 EA1 EA2) as Tf.
      destruct (s5_slow_A s2) as [s3 bf] eqn:ES.
      destruct (rt_slow_A (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)) as [bf' t3] eqn:ER.
      cbn [fst snd] in X1, X2, X3, X4, Tf |- *. subst bf'.
      unfold s5_flush_step.
      destruct bf; [|exact I].
      pose proof ((ep_fb_b _ EP) s3 t3 po pi 0 X2 X3 ltac:(lbs_auto) ((fb_lz_of_tf_g gw gm) p0 t3 E2 Tf) ltac:(lia)) as B.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + destruct (Z.eqb_spec (RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0)) 0) as [E0|Hma2]; cbn [negb] in *.
      * exact I.
      * unfold s5_slow_B. cbv zeta.
        destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (s5_slow_B_state
          s2))) 0); [|exact I].
        exact ((m_slow_B_b_g gw gm EP) s2 p0 po pi Hd1 He1 E2 Hma2).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  match ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b s' |
    _ => True end.
Proof.
  intros s t po pi flush Hd Hm He Hl.
  pose proof (m_slow_step s t po pi flush Hd Hm He Hl) as R.
  pose proof (m_slow_step_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hl) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold fstep_rel in R. destruct (RtDeflate14.ds_step flush t); cbv iota in R; try contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_slow_loop_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush with (s', Some _) => em_core_b_w s' | _ => True end.
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_slow_step_g gw gm EP) s t po pi flush Hd Hm He Hlev) as Hs.
  pose proof ((m_slow_step_b_g gw gm EP) s t po pi flush Hd Hm He Hlev) as Hb.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_slow_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.ds_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply (IH m s' t' po pi flush); try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact I.
  - exact Hb.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  intros n m s t po pi flush Hd Hm He Hl Hn Hmm.
  pose proof (m_slow_loop n m s t po pi flush Hd Hm He Hl Hn Hmm) as R.
  pose proof (m_slow_loop_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hl Hn Hmm) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold floop_rel in R. destruct (RtDeflate14.ds_loop m flush t) as [ob t']. destruct ob; cbv iota in R; try
    contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_deflate_slow_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  em_core_b_w (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_slow_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  pose proof ((m_slow_loop_b_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HB.
  unfold ubsan_halts.Z.DeflateBlk.deflate_slow.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.ds_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    destruct ((m_tail_lit_g gw gm EP) s1 t1 po pi H1 H2 H3) as (J1 & J2 & J3).
    pose proof J1 as (_ & Hl & _).
    pose proof (RiskIface.mi_str _ ((mtg_ms _ _) _ J2)) as Hst.
    assert (Hr : 0 <= (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1))) (Chunk.MIN_MATCH - 1)
                       then RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1)) else Chunk.MIN_MATCH - 1)
                 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1))).
    { unfold Chunk.MIN_MATCH. destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1))) (3 -
      1)); lia. }
    assert (Hv : (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart (s5_tail_lit s1))
      (ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                  then ubsan_halts.Z.DeflateState.ds_strstart (s5_tail_lit s1) else ubsan_halts.Z.DeflateState.MIN_MATCH
                    - 1)
                 = (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1))) (Chunk.MIN_MATCH - 1)
                    then RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t1)) else Chunk.MIN_MATCH - 1))
      by (rewrite (lzr_ss _ _ Hl); reflexivity).
    destruct ((m_tail_insert_core_g gw gm) _ _ po pi _ _ J1 J2 J3 Hv Hr) as (K1 & K2 & K3).
    exact ((m_tail_core_b_g gw gm EP) _ _ po pi flush K1 K2 K3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_slow_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  em_core_b (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hl.
  destruct (m_deflate_slow s t pre_out pre_in flush Hd Hm He Hl) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (m_deflate_slow_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
             (em_inv_w_of s He) Hl).
Qed.
