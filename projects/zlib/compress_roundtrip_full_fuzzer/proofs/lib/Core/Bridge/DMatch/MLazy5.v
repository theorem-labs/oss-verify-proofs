(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLazy5 — group M: pair D15, one whole [deflate_slow] trip
    ([m_slow_step]).

    S5's [deflate_slow_body] against RT's [ds_step]: the top-of-trip fill
    and its early exits ([MFast1.m_early], shared with deflate_fast), the
    insert and lazy search ([MLazy1.m_slow_l2]), then one of the three exits
    ([MLazy4]) with the flush of branch A (group D's [pair_flush_block]).
    The trip relation is deflate_fast's [MFast6.fstep_rel]; the loop
    measure [zlen zs_in + lookahead] goes down on every trip that
    continues. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MLazy2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy3
  Core.Bridge.DMatch.MLazy4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma msr_tf : forall t p0 t3,
  trip_facts p0 t3 ->
  Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm p0)) + RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0) = msr t ->
  msr t3 < msr t.
Proof.
  intros t p0 t3 [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Epend Ews] E.
  unfold msr in *. rewrite F3. lia.
Qed.

Lemma mt_inv_slow_tf_g : forall w m p0 t3,
  mt_inv_g w m p0 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) -> RiskIface.ms_inv t3 -> RiskIface.ms_slow_inv t3 ->
  trip_facts p0 t3 ->
  (* B4: the block's reach across the trip, and the symbol count's bound *)
  trip_blk p0 t3 -> 0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) <= 3 * 2 ^ 15 ->
  mt_inv_g w m t3.
Proof.
  intros w m p0 t3 Hm Hlev Hms Hsl Tf Tb Sb.
  apply ((mt_inv_of_tf_g w m) p0 t3 Hm Hms); [| intros _; exact Hsl | exact Tf |].
  - intros Hq. exfalso. rewrite (rf_cfg _ _ (tf_frame _ _ Tf)) in Hq. lia.
  - apply ((blk_ok_of_trip w m) p0 t3 Hm Tb Sb). destruct (tf_ma _ _ Tf) as [M|[M _]]; lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_slow_tf : forall p0 t3,
  mt_inv p0 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) -> RiskIface.ms_inv t3 -> RiskIface.ms_slow_inv t3 ->
  trip_facts p0 t3 -> trip_blk p0 t3 -> 0 <= PngModel.Trees.ts_symnext (RtDeflate14.d_ts t3) <= 3 * 2 ^ 15 -> mt_inv t3.
Proof.
  intros p0 t3 Hp Hl Hm Hs Tf Tb Sb.
  exact (mt_inv_of_g_frame p0 t3 Hp (tf_frame _ _ Tf)
           (mt_inv_slow_tf_g 15 8 p0 t3 (mt_inv_to_g p0 Hp) Hl Hm Hs Tf Tb Sb)).
Qed.

Theorem m_slow_step_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g w m t -> em_inv_w s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  (fstep_rel_g w m) t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) (RtDeflate14.ds_step flush t).
Proof.
  intros w m EP s t po pi flush Hd Hm He Hlev.
  destruct ((m_early_g w m) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  pose proof (RiskIface.ms_ds_step flush t ((mtg_ms _ _) t Hm) ((mtg_slow _ _) t Hm ltac:(lia))) as [Rs1 Rs2].
  rewrite m_s5_slow_body_shape. unfold RtDeflate14.ds_step in *. change Base.Z_NO_FLUSH with 0 in *.
  set (p0 := RtDeflate14.ds_fill t) in *.
  assert (Ecfg : RtDeflate14.d_cfg p0 = RtDeflate14.d_cfg t) by (subst p0; apply ds_fill_cfg).
  destruct (s5_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | |].
    + (* LBreak *)
      destruct E6 as [C1 C2]. rewrite C1, C2. cbn [fstep_rel_g].
      split; [exact E1|]. split; [exact E2 | exact E3].
    + (* LRet need_more *)
      destruct E6 as [Eb C1]. subst b. rewrite C1. cbn [fstep_rel_g].
      split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. intros _. exact E3.
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2 in *. rewrite m_rt_ds_body_shape in *.
    assert (Hlev' : 4 <= Chunk.dg_level (RtDeflate14.d_cfg p0) <= 9) by (rewrite Ecfg; exact Hlev).
    destruct ((m_slow_l2_g w m) s' p0 po pi E1 E2 E4 ltac:(lia)) as [L1 L2].
    pose proof (m_lz_step s' (s5_slow_l2 s') p0 (RiskIface.ds_l2 p0) po pi E1 L2 L1) as Hd1.
    assert (He1 : em_inv_w (s5_slow_l2 s')) by (exact (em_inv_w_frame s' _ (MFill2.m_em_of_nonlz _ _ L2) E3)).
    set (s2 := s5_slow_l2 s') in *.
    pose proof Hd1 as (_ & Hl1 & _).
    pose proof (lzr_pl _ _ Hl1) as Epl. pose proof (lzr_ml _ _ Hl1) as Eml. pose proof (lzr_ma _ _ Hl1) as Ema.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Epl, Eml, Ema.
    unfold s5_slow_emit, rt_slow_emit in *. cbv zeta in *. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in *.
    rewrite Epl, Eml, Ema. change ubsan_halts.Z.DeflateState.MIN_MATCH with Chunk.MIN_MATCH.
    destruct ((Chunk.MIN_MATCH <=? RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0))
              && (RtDeflate14.ls_matchlen (RiskIface.ds_l2 p0) <=? RtDeflate14.ls_prevlen (RiskIface.ds_l2 p0))) eqn:EA.
    + (* branch A: the previous match, then maybe a flush *)
      apply andb_prop in EA as [EA1 EA2]. apply Z.leb_le in EA1, EA2.
      destruct ((m_slow_A_g w m EP) s2 p0 po pi Hd1 He1 E2 Hlev' Hla1 EA1 EA2) as (X1 & X2 & X3 & X4).
      pose proof ((rt_slow_A_facts_g w m) p0 E2 ltac:(lia) Hla1 EA1 EA2) as Tf.
      pose proof ((rt_slow_A_blk_g w m) p0 E2 ltac:(lia) Hla1 EA1 EA2) as Tb.
      destruct (s5_slow_A s2) as [s3 bf] eqn:ES.
      destruct (rt_slow_A (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0)) as [bf' t3] eqn:ER.
      cbn [fst snd] in X1, X2, X3, X4, Tf, Tb, Rs1, Rs2 |- *. subst bf'.
      unfold s5_flush_step, rt_flush_step in *.
      destruct bf.
      * destruct ((ep_fb _ EP) s3 t3 po pi 0 X2 X3
          ltac:(rewrite (lbs_of_dst_g w m _ _ _ _ X2 ltac:(destruct Tf as [F]; rewrite (rf_cfg _ _ F); exact ((m_cfg_facts_g w m) p0 E2))); lia)
          ((fb_lz_of_tf_g w m) p0 t3 E2 Tf) ltac:(lia)) as (Y1 & Y2 & Y3).
        pose proof (tf_flush p0 t3 0 Tf) as Tf4.
        pose proof (tb_flush p0 t3 0 Tb ltac:(destruct (tf_ma _ _ Tf) as [M|[M _]]; lia)) as Tb4.
        pose proof (rt_fb_symnext 0 t3) as FS4.
        pose proof (s5_flush_none_avail s3) as Hnav.
        destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5.
        destruct (RtDeflate14.flush_block 0 t3) as [r4 t4] eqn:EF4.
        cbn [fst snd] in Y1, Y2, Y3, Tf4, Tb4, FS4, Hnav, Rs1, Rs2.
        assert (Hmt4 : mt_inv_g w m t4)
          by (apply ((mt_inv_slow_tf_g w m) p0 t4 E2 ltac:(lia));
              [destruct r4; exact Rs1 | destruct r4; exact Rs2 | exact Tf4 | exact Tb4
              | rewrite FS4; change (2 ^ 15) with 32768; lia]).
        destruct r5 as [bs|]; cbn [option_map] in Y2; subst r4; cbn [fstep_rel_g].
        -- split; [reflexivity|]. split; [exact Y1|]. split; [exact Hmt4 | exact Y3].
        -- split; [exact Y1|]. split; [exact Hmt4|]. split; [exact (Y3 (Hnav eq_refl))|].
           split; [exact (msr_tf t p0 t4 Tf4 E5)|].
           rewrite (rf_cfg _ _ (tf_frame _ _ Tf4)). exact Ecfg.
      * cbn [fstep_rel_g].
        split; [exact X2|].
        split; [exact ((mt_inv_slow_tf_g w m) p0 t3 E2 ltac:(lia) Rs1 Rs2 Tf Tb
                         ((symnext_of_rel_fr w m p0 _ _ po pi) E2 (tf_frame _ _ Tf) X2))|].
        split; [exact (X4 eq_refl)|].
        split; [exact (msr_tf t p0 t3 Tf E5)|].
        rewrite (rf_cfg _ _ (tf_frame _ _ Tf)). exact Ecfg.
    + destruct (Z.eqb_spec (RtDeflate14.ls_matchavail (RiskIface.ds_l2 p0)) 0) as [E0|Hma2]; cbn [negb] in *.
      * (* branch C: the current string becomes the pending one *)
        destruct (m_slow_C_g s2 (RtDeflate14.setD_ls (RiskIface.ds_l2 p0) p0) po pi Hd1 He1) as [Y1 Y2].
        pose proof ((rt_slow_C_facts_g w m) p0 E2 Hla1) as Tf.
        pose proof ((rt_slow_C_blk_g w m) p0 E2 E0) as Tb.
        cbn [fstep_rel_g].
        split; [exact Y1|].
        split; [exact ((mt_inv_slow_tf_g w m) p0 _ E2 ltac:(lia) Rs1 Rs2 Tf Tb (proj1 (proj1 ((mtg_blk _ _) p0 E2))))|].
        split; [exact Y2|].
        split; [exact (msr_tf t p0 _ Tf E5)|].
        rewrite (rf_cfg _ _ (tf_frame _ _ Tf)). exact Ecfg.
      * (* branch B: the pending literal *)
        destruct ((m_slow_B_g w m EP) s2 p0 po pi Hd1 He1 E2 Hma2) as [Y1 Y2].
        pose proof ((rt_slow_B_facts_g w m) p0 E2 Hla1 Hma2) as Tf.
        pose proof ((rt_slow_B_blk_g w m) p0 E2 Hma2) as Tb.
        pose proof ((symnext_of_rel_fr w m p0 _ _ po pi) E2 (tf_frame _ _ Tf) Y1) as Sb.
        assert (Hav : ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (s5_slow_B_state s2))
                      = RtDeflate14.zs_availout (RtDeflate14.d_strm (rt_slow_B_state (RtDeflate14.setD_ls
                        (RiskIface.ds_l2 p0) p0)))).
        { pose proof Y1 as (_ & _ & _ & _ & _ & Hst). unfold strm_rel in Hst. cbv zeta in Hst.
          destruct Hst as (_ & _ & _ & _ & _ & _ & _ & Hz & _). symmetry. exact Hz. }
        unfold s5_slow_B, rt_slow_B in *. cbv zeta in *. rewrite Hav.
        destruct (Z.eqb_spec (RtDeflate14.zs_availout (RtDeflate14.d_strm (rt_slow_B_state (RtDeflate14.setD_ls
          (RiskIface.ds_l2 p0) p0)))) 0)
          as [Z0|Z0]; cbn [fstep_rel_g].
        -- split; [reflexivity|]. split; [exact Y1|].
           split; [exact ((mt_inv_slow_tf_g w m) p0 _ E2 ltac:(lia) Rs1 Rs2 Tf Tb Sb)|]. exact Y2.
        -- split; [exact Y1|].
           split; [exact ((mt_inv_slow_tf_g w m) p0 _ E2 ltac:(lia) Rs1 Rs2 Tf Tb Sb)|].
           split; [apply Y2; rewrite Hav; exact Z0|].
           split; [exact (msr_tf t p0 _ Tf E5)|].
           rewrite (rf_cfg _ _ (tf_frame _ _ Tf)). exact Ecfg.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_step : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  fstep_rel t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) (RtDeflate14.ds_step flush t).
Proof.
  intros s t po pi flush Hd Hm He Hlev.
  pose proof (m_slow_step_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hlev) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RtDeflate14.d_cfg u = RtDeflate14.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg u) = RtDeflate14.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_ds_step flush t) as Cf.
  revert G Cf. destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.ds_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g fstep_rel RtParamsFacts.rp_st];
    intros G Cf; try exact G.
  - destruct G as (A & B & C & D & E). split; [exact A|]. split; [exact (MT t' Cf B)|].
    split; [exact (EM s' t' po pi A B C)|]. split; [exact D | exact E].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
Qed.
