(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallCH — J2-M4 (c) at Z_HUFFMAN_ONLY / Z_RLE: [em_core_b] on every exit (            ,           )

    D16's [MHuff] / [MRle] (            ) step, loop and tail, with [IRelCall.em_core_b] on the [LRet] / [Some bs]
    exits and at the tail, whatever room is left: an early need_more has [em_inv]; a flush exit is
    [IRelCallC.pair_flush_block_b]; the tail is [IRelCallCF.m_tail_core_b].  The proofs follow MHuff / MRle's (the
    originals are untouched), as IRelCallCF follows MFast6 / MFast7. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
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
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6
  Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  deflate_huff                                                          *)
(* ------------------------------------------------------------------------- *)

(* A Local copy of DMatchIfaceG's Ltac cfg_for (its merged home is not imported here). *)
Local Ltac cfg_for w m t :=
  first [ match goal with Hm : mt_inv_g w m ?p |- _ => exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : rt_frame ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ F); exact ((m_cfg_facts_g w m) p Hm) end
        | match goal with F : emit_facts ?p t, Hm : mt_inv_g w m ?p |- _ =>
            rewrite (rf_cfg _ _ (ef_frame _ _ F)); exact ((m_cfg_facts_g w m) p Hm) end ].
(* A Local copy of DMatchIfaceG's Ltac lbs_auto (its merged home is not imported here). *)
Local Ltac lbs_auto :=
  match goal with |- _ <= ubsan_halts.Z.DeflateState.ds_lit_bufsize ?s =>
    match goal with H : dst_rel s ?t _ _ |- _ =>
      match goal with Hm : mt_inv_g ?w ?m _ |- _ =>
        rewrite (lbs_of_dst_g w m _ _ _ _ H ltac:(cfg_for w m t)); lia
      end
    end
  end.
Theorem m_huff_step_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  match ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b_w s'
    | _ => True end.
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  destruct ((m_huff_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E5 & E6).
  cbv zeta in E1, E2, E3, E5, E6.
  rewrite m_s5_huff_body_shape.
  set (p0 := RtDeflate14.dh_fill t) in *.
  destruct (s5_huff_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I | exact (em_core_b_of_g s' E3)].
  - destruct E6 as (C1 & Hla1).
    destruct ((m_huff_emit_g gw gm EP) s' p0 po pi E1 E3 E2 Hla1) as (X1 & X2 & X3 & X4).
    pose proof ((rt_huff_emit_facts_g gw gm) p0 E2 Hla1) as Ef.
    pose proof ((fb_lz_of_emit_g gw gm) p0 _ E2 Ef) as Hfb.
    destruct (s5_huff_emit s') as [s3 bf] eqn:ES.
    destruct (rt_huff_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb |- *. subst bf'.
    unfold s5_flush_step.
    destruct bf.
    + pose proof ((ep_fb_b _ EP) s3 t3 po pi 0 X2 X3 ltac:(lbs_auto) Hfb ltac:(lia)) as B.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + exact I.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  match ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b s' |
    _ => True end.
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_huff_step s t po pi flush Hd Hm He) as R.
  pose proof (m_huff_step_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold fstep_rel in R. destruct (RtDeflate14.dh_step flush t); cbv iota in R; try contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_huff_loop_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush with (s', Some _) => em_core_b_w s' | _ => True end.
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_huff_step_g gw gm EP) s t po pi flush Hd Hm He) as Hs.
  pose proof ((m_huff_step_b_g gw gm EP) s t po pi flush Hd Hm He) as Hb.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_huff_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.dh_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5). apply (IH m s' t' po pi flush); try assumption; lia.
  - exact I.
  - exact Hb.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_huff_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  intros n m s t po pi flush Hd Hm He Hn Hmm.
  pose proof (m_huff_loop n m s t po pi flush Hd Hm He Hn Hmm) as R.
  pose proof (m_huff_loop_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hn Hmm) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_loop n s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold floop_rel in R. destruct (RtDeflate14.dh_loop m flush t) as [ob t']. destruct ob; cbv iota in R; try
    contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_deflate_huff_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s -> em_core_b_w (fst
    (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_huff_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  pose proof ((m_huff_loop_b_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HB.
  unfold ubsan_halts.Z.DeflateBlk.deflate_huff.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_huff_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.dh_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    pose proof (RiskIface.mi_str _ ((mtg_ms _ _) t1 H2)) as Hst.
    destruct ((m_tail_insert_g gw gm) s1 t1 po pi 0 0 H1 H2 H3 eq_refl ltac:(lia)) as (J1 & J2 & J3).
    exact ((m_tail_core_b_g gw gm EP) _ _ po pi flush J1 J2 (em_inv_w_core _ J3)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_huff_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> em_core_b (fst (ubsan_halts.Z.DeflateBlk.deflate_huff s flush)).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (m_deflate_huff s t pre_out pre_in flush Hd Hm He) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (m_deflate_huff_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
             (em_inv_w_of s He)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  deflate_rle                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_step_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  match ubsan_halts.Z.DeflateBlk.deflate_rle_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b_w s' |
    _ => True end.
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  destruct ((m_rle_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  rewrite m_s5_rle_body_shape.
  set (p0 := RtDeflate14.dr_fill t) in *.
  destruct (s5_rle_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I | exact (em_core_b_of_g s' E3)].
  - destruct E6 as (C1 & C2 & Hla1).
    destruct ((m_rle_run_g gw gm) s' p0 po pi E1 E3 E2 E4) as (R1 & R2 & R3 & R4).
    set (l1 := rt_rle_l1 p0) in *.
    destruct ((m_rle_emit_g gw gm EP) (s5_rle_run s') p0 l1 po pi R1 R2 E2 Hla1 E4 R3 R4) as (X1 & X2 & X3 & X4).
    destruct ((rt_rle_emit_facts_g gw gm) p0 l1 E2 Hla1 R3 R4) as (Ef & Ehd & Epv & Eml0).
    pose proof ((fb_lz_of_emit_g gw gm) p0 _ E2 Ef) as Hfb.
    destruct (s5_rle_emit (s5_rle_run s')) as [s3 bf] eqn:ES.
    destruct (rt_rle_emit_g p0 l1) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb |- *. subst bf'.
    unfold s5_flush_step.
    destruct bf.
    + pose proof ((ep_fb_b _ EP) s3 t3 po pi 0 X2 X3 ltac:(lbs_auto) Hfb ltac:(lia)) as B.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + exact I.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  match ubsan_halts.Z.DeflateBlk.deflate_rle_body s flush with (s', ubsan_halts.Z.DeflateBlk.LRet _) => em_core_b s' | _
    => True end.
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_rle_step s t po pi flush Hd Hm He) as R.
  pose proof (m_rle_step_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_rle_body s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold fstep_rel in R. destruct (RtDeflate14.dr_step flush t); cbv iota in R; try contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_rle_loop_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_rle_loop n s flush with (s', Some _) => em_core_b_w s' | _ => True end.
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_rle_step_g gw gm EP) s t po pi flush Hd Hm He) as Hs.
  pose proof ((m_rle_step_b_g gw gm EP) s t po pi flush Hd Hm He) as Hb.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_rle_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_rle_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.dr_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5). apply (IH m s' t' po pi flush); try assumption; lia.
  - exact I.
  - exact Hb.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match ubsan_halts.Z.DeflateBlk.deflate_rle_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  intros n m s t po pi flush Hd Hm He Hn Hmm.
  pose proof (m_rle_loop n m s t po pi flush Hd Hm He Hn Hmm) as R.
  pose proof (m_rle_loop_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hn Hmm) as G.
  revert R G. destruct (ubsan_halts.Z.DeflateBlk.deflate_rle_loop n s flush) as [s' o]. intros R G.
  destruct o; cbv iota in G |- *; try exact I.
  unfold floop_rel in R. destruct (RtDeflate14.dr_loop m flush t) as [ob t']. destruct ob; cbv iota in R; try
    contradiction.
  destruct R as (_ & D & M & _).
  apply em_core_b_of_w; [|exact G].
  destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
Qed.

Theorem m_deflate_rle_b_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s -> em_core_b_w (fst (ubsan_halts.Z.DeflateBlk.deflate_rle
    s flush)).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_rle_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  pose proof ((m_rle_loop_b_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HB.
  unfold ubsan_halts.Z.DeflateBlk.deflate_rle.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_rle_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.dr_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    pose proof (RiskIface.mi_str _ ((mtg_ms _ _) t1 H2)) as Hst.
    destruct ((m_tail_insert_g gw gm) s1 t1 po pi 0 0 H1 H2 H3 eq_refl ltac:(lia)) as (J1 & J2 & J3).
    exact ((m_tail_core_b_g gw gm EP) _ _ po pi flush J1 J2 (em_inv_w_core _ J3)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_rle_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> em_core_b (fst (ubsan_halts.Z.DeflateBlk.deflate_rle s flush)).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (m_deflate_rle s t pre_out pre_in flush Hd Hm He) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (m_deflate_rle_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
             (em_inv_w_of s He)).
Qed.
