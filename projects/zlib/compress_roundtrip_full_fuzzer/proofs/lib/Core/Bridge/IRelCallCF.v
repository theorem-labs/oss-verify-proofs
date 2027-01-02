(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallCF — J2-M4 (c), the fast loop: [em_core_b] on every exit (            ,           ; WIP)

    [DMatch.MFast6.m_fast_step] / [MFast7]'s loop, tail and [m_deflate_fast] with one more conjunct on the
    [LRet] / [Some bs] exits: the state is in [IRelCall.em_core_b] whatever room is left (the exits come from the
    early need_more, where [em_inv] holds, or from a flush, [IRelCallC.pair_flush_block_b]).  The proofs are
    MFast6 / MFast7's, with that conjunct added; the originals are untouched. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.IRelCall Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition fstep_rel_b_g (gw gm : Z) (t0 : RtDeflate14.DSt) (po pi : list Z) (M0 : Z) (r5 :
  ubsan_halts.Z.DeflateState.deflate_state * ubsan_halts.Z.DeflateBlk.loop_out)
    (rr : RtDeflate14.DsStep) : Prop :=
  (fstep_rel_g gw gm) t0 po pi M0 r5 rr
  /\ match r5 with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b_w s' | _ => True end.

Definition fstep_rel_b (t0 : RtDeflate14.DSt) (po pi : list Z) (M0 : Z) (r5 : ubsan_halts.Z.DeflateState.deflate_state *
  ubsan_halts.Z.DeflateBlk.loop_out)
    (rr : RtDeflate14.DsStep) : Prop :=
  fstep_rel t0 po pi M0 r5 rr
  /\ match r5 with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b s' | _ => True end.

Theorem m_fast_step_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  (fstep_rel_b_g gw gm) t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush) (RtDeflate14.df_step flush
    t).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  split; [exact ((m_fast_step_g gw gm EP) s t po pi flush Hd Hm He Hlev)|].
  destruct ((m_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  pose proof (RiskIface.ms_df_step flush t ((mtg_ms _ _) t Hm) ((mtg_fast _ _) t Hm ltac:(lia))) as [Rs1 Rs2].
  rewrite m_s5_fast_body_shape. unfold RtDeflate14.df_step in *. change Base.Z_NO_FLUSH with 0 in *.
  set (p0 := RtDeflate14.ds_fill t) in *.
  destruct (s5_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | exact I |].
    (* LRet need_more: em_inv_w holds *)
    exact (em_core_b_of_g s' E3).
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2 in *. rewrite m_rt_df_body_shape in *.
    assert (Hlev' : 1 <= Chunk.dg_level (RtDeflate14.d_cfg p0) <= 3) by (subst p0; unfold RtDeflate14.ds_fill,
      RtDeflate14.fill_if;
      destruct (RtDeflate14.ds_need t); [unfold RtDeflate14.fill_window; cbv zeta; cbn [RtDeflate14.d_cfg
        RtDeflate14.setD_ls RtDeflate14.setD_strm]|]; lia).
    destruct ((m_fast_l1_g gw gm) s' p0 po pi E1 E2 E4 ltac:(lia)) as [L1 L2].
    pose proof (m_lz_step s' (s5_fast_l1 s') p0 (RiskIface.df_l1 p0) po pi E1 L2 L1) as Hd1.
    assert (He1 : em_inv_w (s5_fast_l1 s')) by (exact (em_inv_w_frame s' _ (MFill2.m_em_of_nonlz _ _ L2) E3)).
    destruct ((m_fast_emit_g gw gm EP) (s5_fast_l1 s') p0 po pi Hd1 He1 E2 Hlev' E4 Hla1) as (X1 & X2 & X3 & X4).
    pose proof ((rt_fast_emit_facts_g gw gm) p0 E2 ltac:(lia) E4 Hla1) as Ef.
    pose proof ((fb_lz_of_emit_g gw gm) p0 _ E2 Ef) as Hfb.
    destruct (s5_fast_emit (s5_fast_l1 s')) as [s3 bf] eqn:ES.
    destruct (rt_fast_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb |- *. subst bf'.
    unfold s5_flush_step.
    destruct bf.
    + pose proof ((ep_fb_b _ EP) s3 t3 po pi 0 X2 X3
        ltac:(destruct Ef as [EF]; rewrite (lbs_of_dst_g gw gm _ _ _ _ X2 ltac:(rewrite (rf_cfg _ _ EF); exact ((m_cfg_facts_g gw gm) p0 E2))); lia)
        Hfb ltac:(lia)) as B.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + exact I.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fast_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  fstep_rel_b t po pi (msr t) (ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush) (RtDeflate14.df_step flush t).
Proof.
  intros s t po pi flush Hd Hm He Hl.
  pose proof (m_fast_step s t po pi flush Hd Hm He Hl) as R.
  pose proof (m_fast_step_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hl) as G.
  destruct G as [_ G]. split; [exact R|].
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold fstep_rel in R. destruct (RtDeflate14.df_step flush t); cbv iota in R; try contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MFast7.

Theorem m_fast_loop_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush with (s', Some _) => em_core_b_w s' | _ => True end.
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_fast_step_b_g gw gm EP) s t po pi flush Hd Hm He Hlev) as [Hs Hb].
  cbn [ubsan_halts.Z.DeflateBlk.deflate_fast_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.df_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply (IH m s' t' po pi flush); try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact I.
  - exact Hb.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fast_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  intros n m s t po pi flush Hd Hm He Hl Hn Hmm.
  pose proof (m_fast_loop n m s t po pi flush Hd Hm He Hl Hn Hmm) as R.
  pose proof (m_fast_loop_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hl Hn Hmm) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold floop_rel in R. destruct (RtDeflate14.df_loop m flush t) as [ob t']. destruct ob; cbv iota in R; try
    contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Lemma m_tail_core_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_core_w s -> em_core_b_w (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s
    flush)).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  unfold ubsan_halts.Z.DeflateBlk.deflate_tail. unfold Z_FINISH.
  destruct (Z.eqb flush 4).
  - pose proof ((ep_fb_b _ EP) s t po pi 1 Hd He
      ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) t Hm)); lia) ((m_fb_lz_g gw gm) t Hm) ltac:(lia)) as B.
    destruct (ubsan_halts.Z.DeflateBlk.flush_block s 1) as [s' [b|]]; exact B.
  - destruct (negb (ubsan_halts.Z.DeflateState.ds_sym_next s =? 0)) eqn:Esn.
    + pose proof ((ep_fb_b _ EP) s t po pi 0 Hd He
      ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) t Hm)); lia) ((m_fb_lz_g gw gm) t Hm) ltac:(lia)) as B.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s 0) as [s' [b|]]; exact B.
    + apply negb_false_iff, Z.eqb_eq in Esn.
      exact (em_core_b_of_g s (em_inv_of_sym0_g s He Esn)).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_tail_core_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_core s -> em_core_b (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s flush)).
Proof.
  intros s t po pi flush Hd Hm Hc.
  destruct (m_tail_core s t po pi flush Hd Hm Hc) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (m_tail_core_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
             (em_core_w_of s Hc)).
Qed.

Theorem m_deflate_fast_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  em_core_b_w (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_fast_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  pose proof ((m_fast_loop_b_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HB.
  unfold ubsan_halts.Z.DeflateBlk.deflate_fast.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.df_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    pose proof H1 as (_ & Hl1 & _).
    pose proof (RiskIface.mi_str _ ((mtg_ms _ _) t1 H2)) as Hst.
    assert (Hr : 0 <= (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) (Chunk.MIN_MATCH - 1)
                       then RtDeflate14.ls_strstart (RtDeflate14.d_ls t1) else Chunk.MIN_MATCH - 1)
                 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)).
    { unfold Chunk.MIN_MATCH. destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) (3 - 1)); lia. }
    assert (Hv : (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s1) (ubsan_halts.Z.DeflateState.MIN_MATCH - 1) then
      ubsan_halts.Z.DeflateState.ds_strstart s1 else ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                 = (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t1)) (Chunk.MIN_MATCH - 1)
                    then RtDeflate14.ls_strstart (RtDeflate14.d_ls t1) else Chunk.MIN_MATCH - 1))
      by (rewrite (lzr_ss _ _ Hl1); reflexivity).
    destruct ((m_tail_insert_g gw gm) s1 t1 po pi _ _ H1 H2 H3 Hv Hr) as (J1 & J2 & J3).
    exact ((m_tail_core_b_g gw gm EP) _ _ po pi flush J1 J2 (em_inv_w_core _ J3)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_fast_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  em_core_b (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hl.
  destruct (m_deflate_fast s t pre_out pre_in flush Hd Hm He Hl) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (m_deflate_fast_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
             (em_inv_w_of s He) Hl).
Qed.
