(** * Bridge.DMatch.MFast6 — group M: pair D14, one whole [deflate_fast] trip
    ([m_fast_step]).

    S5's [deflate_fast_body] against RT's [df_step]: the top-of-trip fill
    and its early exits ([MFast1.m_early]), the insert and search
    ([MFast2.m_fast_l1]), the emit ([MFast5.m_fast_emit]) and the flush a
    full symbol buffer triggers (group D's [pair_flush_block]).  The trip
    relation [fstep_rel] pairs the two models' outcomes: continue, break, or
    return a block state; after every trip that continues the loop measure
    [zlen zs_in + lookahead] has gone down. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill2 MFill3 MFill4 MLm2 MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast3 MFast4 MFast5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MFill2 MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SLz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz expanded *)
Module SBlk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.

Definition msr (t : RD.DSt) : Z := Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t).

Definition fstep_rel_g (w m : Z) (t0 : RD.DSt) (po pi : list Z) (M0 : Z) (r5 : DS.deflate_state * SBlk.loop_out) (rr : RD.DsStep) : Prop :=
  match r5, rr with
  | (s', SBlk.LCont), RD.DsCont t' => dst_rel s' t' po pi /\ mt_inv_g w m t' /\ em_inv_w s' /\ msr t' < M0
                                     /\ RD.d_cfg t' = RD.d_cfg t0
  | (s', SBlk.LBreak), RD.DsBreak t' => dst_rel s' t' po pi /\ mt_inv_g w m t' /\ em_inv_w s'
  | (s', SBlk.LRet bs), RD.DsRet bs' t' =>
      bs_of bs = bs' /\ dst_rel s' t' po pi /\ mt_inv_g w m t'
      /\ (DS.cs_avail_out (DS.ds_strm s') <> 0 -> em_inv_w s')
  | _, _ => False
  end.

Definition fstep_rel (t0 : RD.DSt) (po pi : list Z) (M0 : Z) (r5 : DS.deflate_state * SBlk.loop_out) (rr : RD.DsStep) : Prop :=
  match r5, rr with
  | (s', SBlk.LCont), RD.DsCont t' => dst_rel s' t' po pi /\ mt_inv t' /\ em_inv s' /\ msr t' < M0
                                     /\ RD.d_cfg t' = RD.d_cfg t0
  | (s', SBlk.LBreak), RD.DsBreak t' => dst_rel s' t' po pi /\ mt_inv t' /\ em_inv s'
  | (s', SBlk.LRet bs), RD.DsRet bs' t' =>
      bs_of bs = bs' /\ dst_rel s' t' po pi /\ mt_inv t'
      /\ (DS.cs_avail_out (DS.ds_strm s') <> 0 -> em_inv s')
  | _, _ => False
  end.

Lemma ds_fill_cfg : forall t, RD.d_cfg (RD.ds_fill t) = RD.d_cfg t.
Proof. intros t. unfold RD.ds_fill, RD.fill_if. destruct (RD.ds_need t); reflexivity. Qed.

Lemma rt_frame_trans : forall a b c, rt_frame a b -> rt_frame b c -> rt_frame a c.
Proof. intros a b c [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. constructor; congruence. Qed.

(** [fb14] at 0 only: zlib 1.4's FLUSH_BLOCK may answer nothing with no room left after a LAST block (its new arm);
    every use is a loop's FLUSH_BLOCK at 0 *)
Lemma s5_flush_none_avail : forall s,
  snd (SBlk.flush_block s 0) = None -> DS.cs_avail_out (DS.ds_strm (fst (SBlk.flush_block s 0))) <> 0.
Proof.
  intros s. unfold SBlk.flush_block. cbv zeta.
  destruct (Z.eqb_spec (DS.cs_avail_out (DS.ds_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.flush_block_only s 0))) 0); cbn [fst snd Z.eqb];
    [discriminate | intros _; assumption].
Qed.

Lemma fb_lz_of_emit_g : forall w m p0 t3, mt_inv_g w m p0 -> emit_facts p0 t3 -> fb_lz t3.
Proof.
  intros w m p0 t3 Hm Ef.
  pose proof ((m_cfg_facts_g w m) p0 Hm) as Hc. pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  pose proof (cfg_geom _ _ _ Hc) as [Hw9 Hm9]. pose proof (pow_pos_w w Hw9) as Pw.
  destruct Ef as [[F1 F2 F3 F4 F5] Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews].
  destruct ((mtg_slid _ _) p0 Hm) as (slid & Z0 & Z1 & Z2 & Z3 & Z4).
  (* B4: the block's reach at p0 (was the whole input below 2^32) *)
  pose proof ((mtg_blk_range _ _) p0 Hm) as Hrg. pose proof ((mtg_bs _ _) p0 Hm) as Hbs. pose proof ((mtg_win _ _) p0 Hm) as Hwin.
  pose proof (RK.mi_winsize _ Hms) as Hwz. pose proof (RK.mi_str _ Hms) as Hst. pose proof (RK.mi_room _ Hms) as Hrm.
  assert (0 <= Chunk.zlen (RD.zs_in (RD.d_strm p0))) by (unfold Chunk.zlen; lia).
  unfold fb_lz. rewrite F1, Ews, Ebs. rewrite ((cfg_w_size _ _) _ Hc) in *.
  split; [lia|]. split; [exact Hwz|]. split; [lia|]. split; [lia|].
  split; [mpow; lia|]. split; [mpow; lia|].
  intros i Hi. rewrite Ew. apply Hwin. lia.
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

Lemma fb_lz_of_emit : forall p0 t3, mt_inv p0 -> emit_facts p0 t3 -> fb_lz t3.
Proof.
  intros. first [ eapply (fb_lz_of_emit_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (fb_lz_of_emit_g 15 8); via_g_close ].
Qed.

(** B4: RT's symbol count is S5's ([sym_rel]), which S5's emission invariant keeps within the symbol buffer. *)
Lemma symnext_of_em : forall s t po pi, dst_rel s t po pi -> em_core_w s ->
  0 <= RT.ts_symnext (RD.d_ts t) <= 3 * 2 ^ 15.
Proof.
  intros s t po pi (_ & _ & _ & (Sn & Sr & _) & _) He.
  pose proof (ecw_symend _ He) as Se. pose proof (ecw_lbs _ He) as Lb.
  change (2 ^ 15) with 32768. lia.
Qed.

Theorem m_fast_step_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g w m t -> em_inv_w s -> 1 <= RC.dg_level (RD.d_cfg t) <= 3 ->
  (fstep_rel_g w m) t po pi (msr t) (SBlk.deflate_fast_body s flush) (RD.df_step flush t).
Proof.
  intros w m EP s t po pi flush Hd Hm He Hlev.
  destruct ((m_early_g w m) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  pose proof (RK.ms_df_step flush t ((mtg_ms _ _) t Hm) ((mtg_fast _ _) t Hm ltac:(lia))) as [Rs1 Rs2].
  rewrite m_s5_fast_body_shape. unfold RD.df_step in *. change Base.Z_NO_FLUSH with 0 in *.
  set (p0 := RD.ds_fill t) in *.
  destruct (s5_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | |].
    + (* LBreak *)
      destruct E6 as [C1 C2]. rewrite C1, C2. cbn [fstep_rel_g].
      split; [exact E1|]. split; [exact E2 | exact E3].
    + (* LRet need_more *)
      destruct E6 as [Eb C1]. subst b. rewrite C1. cbn [fstep_rel_g].
      split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. intros _. exact E3.
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2 in *. rewrite m_rt_df_body_shape in *.
    assert (Hlev' : 1 <= RC.dg_level (RD.d_cfg p0) <= 3) by (subst p0; unfold RD.ds_fill, RD.fill_if;
      destruct (RD.ds_need t); [unfold RD.fill_window; cbv zeta; cbn [RD.d_cfg RD.setD_ls RD.setD_strm]|]; lia).
    destruct ((m_fast_l1_g w m) s' p0 po pi E1 E2 E4 ltac:(lia)) as [L1 L2].
    pose proof (m_lz_step s' (s5_fast_l1 s') p0 (RK.df_l1 p0) po pi E1 L2 L1) as Hd1.
    assert (He1 : em_inv_w (s5_fast_l1 s')) by (exact (em_inv_w_frame s' _ (MFill2.m_em_of_nonlz _ _ L2) E3)).
    destruct ((m_fast_emit_g w m EP) (s5_fast_l1 s') p0 po pi Hd1 He1 E2 Hlev' E4 Hla1) as (X1 & X2 & X3 & X4).
    pose proof ((rt_fast_emit_facts_g w m) p0 E2 ltac:(lia) E4 Hla1) as Ef.
    pose proof ((fb_lz_of_emit_g w m) p0 _ E2 Ef) as Hfb.
    destruct (s5_fast_emit (s5_fast_l1 s')) as [s3 bf] eqn:ES.
    destruct (rt_fast_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb, Rs1, Rs2 |- *. subst bf'.
    destruct Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews Esym Eadv2].
    pose proof ((mtg_ma _ _) p0 E2) as Hma0. pose proof ((mtg_ml _ _) p0 E2) as Hml0. pose proof ((mtg_level _ _) p0 E2) as Hlv0.
    unfold s5_flush_step, rt_flush_step in *.
    destruct bf.
    + (* a flush *)
      assert (Hlb3 : 2 ^ (m + 6) <= DS.ds_lit_bufsize s3).
      { assert (Hc3 : cfg_facts_g w m (RD.d_cfg t3)) by (rewrite (rf_cfg _ _ EF); exact ((m_cfg_facts_g w m) p0 E2)).
        rewrite ((sgg_lit_bufsize _ _) _ ((m_s5_geom_cf_g w m) s3 t3 (proj1 X2) Hc3)). lia. }
      destruct ((ep_fb _ EP) s3 t3 po pi 0 X2 X3 Hlb3 Hfb ltac:(lia)) as (Y1 & Y2 & Y3).
      destruct (rt_fb_frame 0 t3) as [FF FL].
      pose proof (rt_fb_symnext 0 t3) as FS.
      pose proof (s5_flush_none_avail s3) as Hnav.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5.
      destruct (RD.flush_block 0 t3) as [r4 t4] eqn:EF4.
      cbn [fst snd] in Y1, Y2, Y3, FF, FL, FS, Hnav, Rs1, Rs2.
      assert (FR : rt_frame p0 t4) by exact (rt_frame_trans _ _ _ EF FF).
      assert (Hmt4 : mt_inv_g w m t4).
      { apply ((mt_inv_trip_g w m) p0 t4 E2).
        - destruct r4; exact Rs1.
        - intros _. destruct r4; exact Rs2.
        - intros Hq. exfalso. rewrite (rf_cfg _ _ FR) in Hq. lia.
        - exact FR.
        - rewrite FL. rt_ls. exact Ew.
        - rewrite FL. rt_ls. exact Ehw.
        - rewrite FL. rt_ls. rewrite Ema. destruct Hma0 as [M|[M1 M2]]; [left; exact M | right; split; [exact M1 | lia]].
        - rewrite FL. rt_ls. lia.
        - rewrite FL. rt_ls. rewrite Epl. exact (proj2 Hml0).
        - rewrite FL. rt_ls. exact Esum.
        - rewrite FL. rt_ls. lia.
        - rewrite FL. rt_ls. right; lia.
        - rewrite FL. rt_ls. intros Hq. exfalso. change RC.MIN_MATCH with 3 in Hq. lia.
        - rewrite FL. rt_ls. intros Hq. change RC.MIN_MATCH with 3 in Hq. lia.
        - (* B4: right after the flush: block_start = strstart, no symbol *)
          pose proof (RK.mi_winsize _ ((mtg_ms _ _) p0 E2)) as Wz0. pose proof (RK.mi_wsize _ ((mtg_ms _ _) p0 E2)) as Ws0.
          apply blk_ok_flushed; [exact FS | rewrite FL; rt_ls; rewrite Ews; lia |].
          rewrite FL. rt_ls. rewrite Ema. destruct Hma0 as [M|[M1 M2]]; lia. }
      destruct r5 as [bs|]; cbn [option_map] in Y2; subst r4; cbn [fstep_rel_g].
      * split; [reflexivity|]. split; [exact Y1|]. split; [exact Hmt4 | exact Y3].
      * split; [exact Y1|]. split; [exact Hmt4|]. split; [exact (Y3 (Hnav eq_refl))|].
        split; [|rewrite (rf_cfg _ _ FR); subst p0; apply ds_fill_cfg].
        unfold msr. rewrite (rf_in _ _ FF), FL. rt_ls. rewrite (rf_in _ _ EF). unfold msr in E5.
        subst p0. lia.
    + (* no flush *)
      cbn [fstep_rel_g].
      split; [exact X2|]. split.
      * apply ((mt_inv_trip_g w m) p0 t3 E2 Rs1 (fun _ => Rs2)).
        -- intros Hq. exfalso. rewrite (rf_cfg _ _ EF) in Hq. lia.
        -- exact EF.
        -- exact Ew.
        -- exact Ehw.
        -- rewrite Ema. destruct Hma0 as [M|[M1 M2]]; [left; exact M | right; split; [exact M1 | lia]].
        -- lia.
        -- rewrite Epl. exact (proj2 Hml0).
        -- exact Esum.
        -- lia.
        -- left; exact Ebs.
        -- intros Hq. exfalso. change RC.MIN_MATCH with 3 in Hq. lia.
        -- intros Hq. change RC.MIN_MATCH with 3 in Hq. lia.
        -- (* B4: one symbol tallied, at most 258 bytes covered, the block start kept *)
           apply ((blk_ok_trip w m) p0 t3 E2 Ews (symnext_of_em _ _ po pi X2 X3) Ebs).
           rewrite Esym, Ema. lia.
      * split; [exact (X4 eq_refl)|].
        split; [|rewrite (rf_cfg _ _ EF); subst p0; apply ds_fill_cfg].
        unfold msr. rewrite (rf_in _ _ EF). unfold msr in E5. subst p0. lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fast_step : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 1 <= RC.dg_level (RD.d_cfg t) <= 3 ->
  fstep_rel t po pi (msr t) (SBlk.deflate_fast_body s flush) (RD.df_step flush t).
Proof.
  intros s t po pi flush Hd Hm He Hlev.
  pose proof (m_fast_step_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hlev) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RD.d_cfg u = RD.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : RC.dg_wrap (RD.d_cfg u) = RD.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_df_step flush t) as Cf.
  revert G Cf. destruct (SBlk.deflate_fast_body s flush) as [s' [| |bs]];
    destruct (RD.df_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g fstep_rel RtParamsFacts.rp_st];
    intros G Cf; try exact G.
  - destruct G as (A & B & C & D & E). split; [exact A|]. split; [exact (MT t' Cf B)|].
    split; [exact (EM s' t' po pi A B C)|]. split; [exact D | exact E].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
Qed.
