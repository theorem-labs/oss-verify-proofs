(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallL0M — J2-M4 at level 0, the marker flushes, part 2: deflate() at level 0 at all six flushes
      gzio and the harness pass (            ,           ;           s2, the level-0 flush gap)

    IRelCallL0T's [m4b_call_l0_g] covers Z_NO_FLUSH / Z_FINISH; IRelParamsC's [m4b_call_mt0b_g] covers Z_BLOCK.
    Here Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH at level 0, at every window / memory level, after
                's IRelCallM5D driver at levels 1-9, and the six-flush call:
    - [disp0m_g]: the level-0 dispatch at any flush, with an empty queue at block_done (DStoredL0B);
    - the markers on level 0's invariants: [pair_tr_align0_g] / [e0_tr_align_g] (Z_PARTIAL_FLUSH), [pair_tsb0_l0_g]
      (the empty stored block), [pair_full_reset0_g] / [mt0_full_reset_g] / [e0_reset_clear_g] (Z_FULL_FLUSH:
      CLEAR_HASH, then the strstart / block_start / insert reset; level 0 has no lookahead, so the reset always runs);
    - [br_blocks_l0m_g]: the block driver at the three markers; [br_blocks_l0_all_g]: at all six flushes (IRelCallL0T
      at Z_NO_FLUSH / Z_FINISH, IRelParamsC at Z_BLOCK);
    - [m4b_body_l0m_g], [m4b_call_mt0m_g], [m4b_call_fin0m_g]: IRelCallL0T's body and calls at the six flushes (at
      FINISH_STATE a flush other than Z_FINISH is Z_STREAM_ERROR on both sides);
    - [m4b_call_l0m_g : M4b_call_l0m_g]: IRelCallL0.M4b_call_l0_g with [m2f flush] for its two flushes.
    J2Top.S5L0b / S5L0c are the same steps at window 15 / memory level 8 without raw streams (          ); the
    proofs here follow them, over the general forms, with IRelCallL0T's raw (wrap 0) arms.
    NEW; additive.  Pure Gallina, image-INDEPENDENT; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStTripG
  Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTailG Core.Bridge.DEmit.DStored
  Core.Bridge.DEmit.DStoredIface Core.Bridge.DEmit.DStEm0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallD Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallB Core.Bridge.IRelCallF Core.Bridge.IRelCallT Core.Bridge.IRelCallR2
  Core.Bridge.IRelCallM5R Core.Bridge.IRelCallM5P Core.Bridge.IRelCallM5D Core.Bridge.IRelCallM5T
  Core.Bridge.IRelCallL0 Core.Bridge.IRelCallL0K Core.Bridge.IRelCallL0H Core.Bridge.IRelCallL0T
  Core.Bridge.IRelParamsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DStoredL0 Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DSt5L0
  Core.Bridge.DEmit.DStoredL0B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrDeflate
  Core.Bridge.DEmit.BrDeflateGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The dispatch at level 0, any flush, with the queue at block_done      *)
(* ------------------------------------------------------------------------- *)

Theorem disp0m_g : forall w m s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s flush)) = fst (RtDeflate14.dispatch flush t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) (snd (RtDeflate14.dispatch flush t)) pre_out pre_in
  /\ mt0_inv_g w m (snd (RtDeflate14.dispatch flush t))
  /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.run_compress_func s flush))
  /\ (fst (RtDeflate14.dispatch flush t) = RtDeflate14.FinishDone -> ubsan_halts.Z.DeflateState.ds_pending (fst
    (ubsan_halts.Z.Deflate.run_compress_func s flush)) = 0)
  /\ (fst (RtDeflate14.dispatch flush t) = RtDeflate14.BlockDone ->
      ubsan_halts.Z.DeflateState.ds_pending (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) = 0
      /\ ubsan_halts.Z.DeflateState.ds_pending_out (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) = 0).
Proof.
  intros w m s t pre_out pre_in flush Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof ((m0g_level _ _) _ H0) as L0.
  unfold ubsan_halts.Z.Deflate.run_compress_func, RtDeflate14.dispatch. rewrite Hlev, L0. change (Z.eqb 0 0) with true.
    cbv iota.
  pose proof ((sti_entry0_g w m) s t pre_out pre_in Hrel H0 He Hp) as Si.
  destruct ((st_deflate_stored_l0bd_w w m) s t pre_out pre_in flush Si ((mt0_rp_g w m) t H0) He)
    as (A & B & C & D & E & F & G & K & K2).
  split; [exact A|]. split; [exact B|]. split; [exact ((mt0_of_g w m) t _ H0 D E F)|]. split; [exact G|].
  split; [exact K|].
  intros Eb. pose proof (K2 Eb) as S. exact (conj ((si_pend_g w m) _ _ _ _ S) ((si_pout_g w m) _ _ _ _ S)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The markers on level 0's invariants                                   *)
(* ------------------------------------------------------------------------- *)

Theorem pair_tr_align0_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out
    s = 0 ->
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s * 4 -> 128 <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768 ->
  0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16 ->
  dst_rel (ubsan_halts.Z.Trees.tr_align s) (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts t)) t)
    pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel P0 PO0 Hpbl Hlbs Hv Hbb.
  destruct (tr_align_facts s Hv Hbb) as (Fpo & Pr & _).
  apply (dst_rel_bw4_g s (ubsan_halts.Z.Trees.tr_align s) t (PngModel.Trees.tr_align (RtDeflate14.d_ts t)) pre_out
    pre_in Hrel); [lia | apply bw4_tr_align
    | apply tbw_tr_align |].
  pose proof Hrel as (_ & _ & Hb & _).
  unfold PngModel.Trees.tr_align. cbv zeta. cbn [PngModel.Trees.ts_bw PngModel.Trees.set_bw].
  exact (br_tr_align s _ Hb PO0 ltac:(lia) Hv Hbb).
Qed.

Lemma q5_tr_align0 : forall s0 s, q5 s0 s -> 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 -> q5 s0
  (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s0 s (T & P & B) Hv.
  pose proof (bw4_tr_align s) as (E & L & _).
  destruct (tr_align_facts s Hv B) as (_ & _ & _ & B' & _).
  split; [rewrite E, tv_set4; [exact T | exact L]|]. split; [exact (tr_align_PBB s P) | exact B'].
Qed.

Lemma e0_tr_align_g : forall s, em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  em_core_b0_w (ubsan_halts.Z.Trees.tr_align s).
Proof.
  intros s He P0 PO0.
  destruct (e0_all_g s He) as (_ & _ & Bv & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  pose proof (q5_of_e0_g s He) as Q. pose proof Q as (_ & _ & Bb).
  destruct (tr_align_facts s Bv Bb) as (Fpo & Pr & V & B & _).
  pose proof (bw4_proj _ _ (bw4_tr_align s)) as (Epo & Est & _).
  pose proof (bw4_tr_align s) as (_ & L & _).
  apply (em_core_b0_of_g s (ubsan_halts.Z.Trees.tr_align s) He (q5_tr_align0 s s Q Bv)); rewrite ?Est, ?L; first [exact
    V | lia].
Qed.

Theorem pair_tsb0_l0_g : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
    ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  dst_rel (ubsan_halts.Z.Trees.tr_stored_block s None 0 0) (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0
    (RtDeflate14.d_ts t)) t) pre_out pre_in
  /\ em_core_b0_w (ubsan_halts.Z.Trees.tr_stored_block s None 0 0).
Proof.
  intros s t pre_out pre_in Hrel He P0 PO0.
  destruct (e0_all_g s He) as (_ & Hsn & Bv & Q1 & Q2 & Q3 & Q4 & K1 & K2 & K3 & Pl & Lb).
  pose proof (q5_of_e0_g s He) as Q.
  destruct (tsb0_facts s ltac:(lia)) as (Fpo & Pr & V & B & PB).
  pose proof (bw4_tr_stored_block s None 0 0 ltac:(lia)) as Hbw.
  pose proof (bw4_proj _ _ Hbw) as (Epo & Est & _).
  pose proof Hbw as (_ & L & _).
  split.
  - destruct (pair_tr_stored_block s t pre_out pre_in None 0 0 [] Hrel Hsn PO0 ltac:(lia) ltac:(lia)
                ltac:(split; reflexivity)) as (H & _ & _).
    exact H.
  - apply (em_core_b0_of_g s _ He (q5_tsb s s None 0 0 Q ltac:(lia) ltac:(intros off E; discriminate E)));
      rewrite ?Est, ?L; first [rewrite V; lia | lia].
Qed.

Lemma pair_clear_hash0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  dst_rel (ubsan_halts.Z.DeflateLz.clear_hash s) (RtDeflate14.setD_ls (RtDeflate14.clear_hash (RtDeflate14.d_cfg t)
    (RtDeflate14.d_ls t)) t) po pi.
Proof.
  intros w m s t po pi Hrel Hc.
  pose proof Hrel as (Hg & Hlz & _).
  destruct ((m_clear_hash_g w m) s t Hlz ((m_s5_geom_cf_g w m) s t Hg Hc) Hc) as (Hl & Hv).
  exact (m_lz_step s (ubsan_halts.Z.DeflateLz.clear_hash s) t _ po pi Hrel Hv Hl).
Qed.

Lemma pair_full_reset0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  dst_rel (s5_reset (ubsan_halts.Z.DeflateLz.clear_hash s)) (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash
    (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t) po pi.
Proof.
  intros w m s t po pi Hrel Hc.
  exact (pair_reset _ _ po pi ((pair_clear_hash0_g w m) s t po pi Hrel Hc)).
Qed.

Lemma e0_reset_clear_g : forall s, em_core_b0_w s -> em_core_b0_w (s5_reset (ubsan_halts.Z.DeflateLz.clear_hash s)).
Proof.
  intros s He.
  assert (H1 : em_core_b0_w (ubsan_halts.Z.DeflateLz.clear_hash s)) by (apply (em_core_b0_same_g _ _ He); reflexivity).
  apply (em_core_b0_same_g _ _ H1); reflexivity.
Qed.

Lemma cfg_of_mt0_g : forall w m t, mt0_inv_g w m t -> cfg_facts_g w m (RtDeflate14.d_cfg t).
Proof. intros w m t H. exact (proj1 ((idle_facts_g w m) t H)). Qed.

(** IRelCallL0K's [mt0_of_g] without its head / prev frame premises (its proof does not read them). *)
Definition fr0 (t t' : RtDeflate14.DSt) : Prop :=
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t /\ RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t
  /\ RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = RtDeflate14.ls_matchavail (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t).

Theorem mt0_of0_g : forall w m t t', mt0_inv_g w m t -> fr0 t t' -> rp t' -> (sti_rt_w w m) t' -> mt0_inv_g w m t'.
Proof.
  intros w m t t' H0 (Fc & Fw & Fl & Fz & Fma & Fml & Fpl) (Ch & I' & Hw' & S')
    (Hc' & Hrb' & Hwz' & Hbs' & Hss' & Hd' & Hin' & Hwin' & Hins' & Hsym').
  pose proof H0 as [L A I C B N Ma0 Ml0 Pl0].
  pose proof ((cfg_w_size _ _) _ Hc') as Cws'.
  destruct I as [Geo Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Hch Hws Hmd Hwz Hstr Hlk Hrm Hins Hwm Hhm Hwp].
  revert Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp. idle_cbn. intros Lv Cfg Wr Hws Hmd Hwz Hlk Hwm Hhm Stg Hwp.
  constructor.
  - rewrite Fc. exact L.
  - rewrite Fl. exact A.
  - constructor; idle_cbn.
    + exact Geo.
    + rewrite Fc. exact Lv.
    + rewrite Fc, Fw. exact Cfg.
    + rewrite Fw. exact Wr.
    + exact Hrb'.
    + constructor; idle_cbn; rewrite ?Fc, ?Fz, ?Fl.
      * (* option A's chain form: head all NIL, the empty slot set *)
        unfold MsDefs.ms_chain_ok. idle_cbn. split.
        -- intros i _. split; [unfold RtDeflate14.NIL; lia | left; reflexivity].
        -- exists (fun _ => False). split; [intros i _; left; reflexivity | intros q []].
      * exact Hws.
      * exact Hmd.
      * exact Hwz.
      * lia.
      * exact Hlk.
      * lia.
      * exact I'.
      * exact Hwm.
      * exact Hhm.
      * exact Hwp.
    + intros _. unfold MsDefs.ms_fast_inv. idle_cbn. unfold Chunk.MIN_MATCH. lia.
    + intros E. rewrite Fc in E. lia.
    + exact Hwin'.
    + left. reflexivity.
    + unfold Chunk.MIN_MATCH. lia.
    + exact (proj2 Hbs').
    + rewrite Hwz' in Hw'. exact Hw'.
    + exists (Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t')) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t')).
      rewrite Fl, A. repeat split; lia.
    + (* B4: level 0 tallies nothing (sti_rt_w's symbol count 0) and keeps its block inside the window *)
      split; [| exact Hin'].
      unfold blk_ok. idle_cbn. cbn [RtDeflate14.d_ts RtDeflate14.setD_ls]. change (2 ^ 15) with 32768 in *. lia.
    + intros E. unfold Chunk.MIN_MATCH in E. lia.
    + rewrite Fc. exact Stg.
  - exact Ch.
  - exact (proj1 Hbs').
  - rewrite Cws'. exact (proj2 Hins').
  - rewrite Fma. exact Ma0.
  - rewrite Fml. exact Ml0.
  - rewrite Fpl. exact Pl0.
Qed.

Lemma chain_ok_nilh0 : forall g l, (forall i, 0 <= i < Chunk.dg_hash_size g -> RtDeflate14.ls_head l i =
  RtDeflate14.NIL) ->
  MsDefs.ms_chain_ok g l.
Proof.
  intros g l Hh. unfold MsDefs.ms_chain_ok. split.
  - intros i Hi. rewrite (Hh i Hi). unfold RtDeflate14.NIL. split; [lia | left; reflexivity].
  - exists (fun _ => False). split.
    + intros i Hi. left. exact (Hh i Hi).
    + intros q F. destruct F.
Qed.

Lemma head_cleared0 : forall g l k i, 0 <= i < Chunk.dg_hash_size g ->
  RtDeflate14.ls_head (RtDeflate14.setL_strstart k (rt_reset (RtDeflate14.clear_hash g l))) i = RtDeflate14.NIL
  /\ RtDeflate14.ls_head (rt_reset (RtDeflate14.clear_hash g l)) i = RtDeflate14.NIL.
Proof.
  intros g l k i Hi.
  unfold rt_reset, RtDeflate14.clear_hash.
  cbn [RtDeflate14.ls_head RtDeflate14.setL_head RtDeflate14.setL_insert RtDeflate14.setL_blockstart
    RtDeflate14.setL_strstart].
  replace ((0 <=? i) && (i <? Chunk.dg_hash_size g)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  split; reflexivity.
Qed.

Lemma mt0_full_reset_g : forall w m t, mt0_inv_g w m t ->
  mt0_inv_g w m (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t).
Proof.
  intros w m t H.
  destruct ((idle_facts_g w m) t H) as (Hc & Hw & Hrb & Hwz & Hins & Hss & Hbs & Hhw & Hdone & Hinl & Hwin).
  pose proof H as [L A I C B N Ma Ml Pl].
  pose proof ((mt0_rp_g w m) t H) as (_ & _ & Hhw2 & _).
  assert (P2 : 0 <= 2 ^ w) by (apply Z.pow_nonneg; lia).
  apply ((mt0_of0_g w m) t); [exact H | | | ].
  - unfold fr0. repeat split; reflexivity.
  - unfold rp. split; [|split; [|split]].
    + destruct C as (Cm & _ & _). unfold chain_m. cbv zeta.
      cbn [RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls].
      split; [exact Cm|]. split.
      * intros _. apply chain_ok_nilh0. intros i Hi. exact (proj2 (head_cleared0 _ _ 0 i Hi)).
      * intros _. apply chain_ok_nilh0. intros i Hi. exact (proj1 (head_cleared0 _ _ _ i Hi)).
    + unfold rt_reset. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_insert RtDeflate14.setL_blockstart
      RtDeflate14.setL_strstart RtDeflate14.ls_insert
                            RtDeflate14.ls_strstart]. lia.
    + unfold rt_reset, RtDeflate14.clear_hash. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_insert
      RtDeflate14.setL_blockstart RtDeflate14.setL_strstart
                                           RtDeflate14.setL_head RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].
                                             exact Hhw2.
    + unfold rt_reset, RtDeflate14.clear_hash. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_insert
      RtDeflate14.setL_blockstart RtDeflate14.setL_strstart
                                           RtDeflate14.setL_head RtDeflate14.ls_strstart RtDeflate14.ls_windowsize].
                                             lia.
  - unfold sti_rt_w, rt_reset, RtDeflate14.clear_hash.
    cbn [RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_wrap RtDeflate14.setD_ls
      RtDeflate14.setL_insert RtDeflate14.setL_blockstart RtDeflate14.setL_strstart
         RtDeflate14.setL_head RtDeflate14.ls_windowsize RtDeflate14.ls_blockstart RtDeflate14.ls_strstart
           RtDeflate14.ls_window RtDeflate14.ls_insert].
    assert (Z0 : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
    split; [exact Hc|]. split; [exact Hrb|]. split; [exact Hwz|]. split; [lia|]. split; [lia|].
    split; [exact Z0|]. split; [exact Hinl|]. split; [exact Hwin|]. split; [lia|].
    (* B4: the reset keeps the symbol count, bounded by the idle state's block field *)
    exact (proj1 (proj1 ((mtg_blk _ _) _ I))).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The driver at the three markers, and at all six flushes               *)
(* ------------------------------------------------------------------------- *)

(** After the marker at level 0: the flush, then Z_OK (with last_flush -1 when the room is full). *)
Ltac finish0_g w m Hrelm Hmtm Hbm :=
  lazymatch type of Hrelm with dst_rel ?sm ?tm ?po ?pi =>
    destruct (em_core_b0_facts_g sm Hbm) as (mF1 & mF2 & mF3 & mF4 & mF5 & mF6 & mF7);
    pose proof (dst_flush_pending_b sm tm po pi Hrelm mF1 mF2 mF3 mF4 mF5 mF6 mF7) as mRel3;
    pose proof (em_core_b0_fp_g sm Hbm) as mB3;
    pose proof ((mt0_fp_g w m) tm Hmtm) as mMt3;
    destruct (dst_rel_avail _ _ _ _ mRel3) as [mA3 _];
    rewrite mA3;
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending sm))) 0) eqn:mEz3;
    [ eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact (dst_rel_set_last_flush _ _ po pi (-1) (-1) eq_refl mRel3)|];
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) mMt3) | exact (e0_set_last_flush_g _ (-1) mB3)]
    | eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact mRel3|]; split; [left; exact mMt3 | exact mB3] ]
  end.

Theorem br_blocks_l0m_g : forall w m s t pre_out pre_in flush,
  (flush = 1 \/ flush = 2 \/ flush = 3) ->
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (s5_tail s flush)).
Proof.
  intros w m s t pre_out pre_in flush Hf Hrel H0 He Hp.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Hao Hai].
  pose proof (dst_rel_la _ _ _ _ Hrel) as Hla.
  assert (Fno : Z.eqb flush Z_NO_FLUSH = false) by (destruct Hf as [->|[->| ->]]; reflexivity).
  assert (Fno' : Z.eqb flush Base.Z_NO_FLUSH = false) by (destruct Hf as [->|[->| ->]]; reflexivity).
  assert (Ffi : negb (Z.eqb flush Z_FINISH) = true) by (destruct Hf as [->|[->| ->]]; reflexivity).
  assert (Ffi' : negb (Z.eqb flush Base.Z_FINISH) = true) by (destruct Hf as [->|[->| ->]]; reflexivity).
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  rewrite <- Hai, Hla, <- Hstat.
  rewrite Fno, Fno'.
  change (ubsan_halts.Z.DeflateState.ds_status s =? RtDeflate14.FINISH_STATE) with (ubsan_halts.Z.DeflateState.ds_status
    s =? ubsan_halts.Z.DeflateState.FINISH_STATE).
  cbn [negb andb].
  destruct (negb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) =? 0) || negb (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) =? 0)
            || negb (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.FINISH_STATE)) eqn:Ec.
  2:{ cbv beta iota. rewrite Ffi, Ffi'. cbv iota.
      exists Z_OK, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel|].
      split; [left; exact H0 | exact He]. }
  cbv beta iota.
  pose proof ((disp0m_g w m) s t pre_out pre_in flush Hrel H0 He Hp) as (Hbs & Hrel1 & Hmt1 & Hb1 & _ & Hbd).
  destruct (ubsan_halts.Z.Deflate.run_compress_func s flush) as [s1 bst] eqn:Er.
  destruct (RtDeflate14.dispatch flush t) as [bs sa] eqn:Ed.
  cbn [fst snd] in Hbs, Hrel1, Hmt1, Hb1, Hbd.
  destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
  destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in Hbd |- *.
  - (* need_more *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    rewrite Ha1.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt0_set_lastflush_g w m) sa (-1) Hmt1) | exact (e0_set_last_flush_g s1 (-1) Hb1)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel1|]. split; [left; exact Hmt1 | exact Hb1].
  - (* block_done: the marker, the flush, Z_OK *)
    destruct (Hbd eq_refl) as (P1 & PO1).
    destruct (e0_all_g s1 Hb1) as (_ & _ & Bv & _ & _ & _ & _ & _ & _ & _ & Pl & Lb).
    pose proof (q5_of_e0_g s1 Hb1) as (_ & _ & Bb).
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    destruct Hf as [-> | [-> | ->]]; eval_flush_tests; cbv beta iota delta [negb].
    + (* Z_PARTIAL_FLUSH: _tr_align *)
      pose proof (pair_tr_align0_g s1 sa pre_out pre_in Hrel1 P1 PO1 Pl Lb Bv Bb) as Hrelm.
      assert (Hmtm : mt0_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts sa)) sa))
        by (apply ((mt0_inv_frame_g w m) sa); first [reflexivity | exact Hmt1]).
      pose proof (e0_tr_align_g s1 Hb1 P1 PO1) as Hbm.
      finish0_g w m Hrelm Hmtm Hbm.
    + (* Z_SYNC_FLUSH: the empty stored block *)
      destruct (pair_tsb0_l0_g s1 sa pre_out pre_in Hrel1 Hb1 P1 PO1) as (Hrelm & Hbm).
      assert (Hmtm : mt0_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa))
        sa))
        by (apply ((mt0_inv_frame_g w m) sa); first [reflexivity | exact Hmt1]).
      finish0_g w m Hrelm Hmtm Hbm.
    + (* Z_FULL_FLUSH: the empty stored block, CLEAR_HASH, the reset (no lookahead at level 0) *)
      destruct (pair_tsb0_l0_g s1 sa pre_out pre_in Hrel1 Hb1 P1 PO1) as (Hrel2 & Hb2).
      assert (Hmt2 : mt0_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa))
        sa))
        by (apply ((mt0_inv_frame_g w m) sa); first [reflexivity | exact Hmt1]).
      set (X := ubsan_halts.Z.Trees.tr_stored_block s1 None 0 0) in *.
      set (Y := RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa)) sa) in *.
      assert (Ela : ubsan_halts.Z.DeflateState.ds_lookahead (ubsan_halts.Z.DeflateLz.clear_hash X) =
        RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y))).
      { rewrite s5_clear_hash_la. exact (dst_rel_la _ _ _ _ Hrel2). }
      rewrite Ela.
      assert (Hla0 : RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y)) = 0)
        by exact ((m0g_la _ _) _ Hmt2).
      rewrite Hla0. change (Z.eqb 0 0) with true. cbv iota.
      pose proof ((pair_full_reset0_g w m) X Y pre_out pre_in Hrel2 ((cfg_of_mt0_g w m) Y Hmt2)) as Hrelm.
      pose proof ((mt0_full_reset_g w m) Y Hmt2) as Hmtm.
      pose proof (e0_reset_clear_g X Hb2) as Hbm.
      unfold s5_reset, rt_reset in Hrelm, Hmtm, Hbm.
      finish0_g w m Hrelm Hmtm Hbm.
  - (* finish_started (deflate_stored does not return it below Z_FINISH; handled as written) *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    pose proof (dst_rel_set_status s1 sa pre_out pre_in ubsan_halts.Z.DeflateState.FINISH_STATE RtDeflate14.FINISH_STATE
      eq_refl Hrel1) as Hrel2.
    pose proof ((mt0_set_status_g w m) sa RtDeflate14.FINISH_STATE Hmt1) as Hmt2.
    pose proof (e0_set_status_g s1 ubsan_halts.Z.DeflateState.FINISH_STATE Hb1) as Hb2.
    assert (Ea : RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.setD_status RtDeflate14.FINISH_STATE sa))
                 = ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
                   (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) by exact Ha1.
    rewrite Ea.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateState.set_status s1 ubsan_halts.Z.DeflateState.FINISH_STATE))) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel2)|].
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact (e0_set_last_flush_g _ (-1) Hb2)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact Hmt2 | exact Hb2].
  - (* finish_done (likewise): FINISH_STATE, and Z_OK below Z_FINISH *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    pose proof (dst_rel_set_status s1 sa pre_out pre_in ubsan_halts.Z.DeflateState.FINISH_STATE RtDeflate14.FINISH_STATE
      eq_refl Hrel1) as Hrel2.
    pose proof ((mt0_set_status_g w m) sa RtDeflate14.FINISH_STATE Hmt1) as Hmt2.
    pose proof (e0_set_status_g s1 ubsan_halts.Z.DeflateState.FINISH_STATE Hb1) as Hb2.
    rewrite Ffi, Ffi'. cbv iota.
    eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
    split; [exact Hrel2|]. split; [left; exact Hmt2 | exact Hb2].
Qed.

(** The driver at all six flushes: IRelCallL0T at Z_NO_FLUSH / Z_FINISH, IRelParamsC at Z_BLOCK, the markers here. *)
Theorem br_blocks_l0_all_g : forall w m s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (s5_tail s flush)).
Proof.
  intros w m s t pre_out pre_in flush [H0|[H4|[H1|[H2|[H3|H5]]]]] Hrel Hmt He Hp.
  - exact ((br_blocks_l0_g w m) s t pre_out pre_in flush (or_introl H0) Hrel Hmt He Hp).
  - exact ((br_blocks_l0_g w m) s t pre_out pre_in flush (or_intror H4) Hrel Hmt He Hp).
  - exact ((br_blocks_l0m_g w m) s t pre_out pre_in flush (or_introl H1) Hrel Hmt He Hp).
  - exact ((br_blocks_l0m_g w m) s t pre_out pre_in flush (or_intror (or_introl H2)) Hrel Hmt He Hp).
  - exact ((br_blocks_l0m_g w m) s t pre_out pre_in flush (or_intror (or_intror H3)) Hrel Hmt He Hp).
  - subst flush. exact ((br_blocks_l0b_g w m) s t pre_out pre_in Hrel Hmt He Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The body and the calls at the six flushes                             *)
(* ------------------------------------------------------------------------- *)

Lemma m4b_body_l0m_g : forall w m s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s -> ubsan_halts.Z.DeflateState.ds_pending s = 0 ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  exists code t', RtDeflate14.deflate_body flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_body s flush) = code
    /\ dst_rel (fst (s5_body s flush)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (s5_body s flush)).
Proof.
  intros w m s t pre_out pre_in flush Hfl Hrel H0 He Hp Hst.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & Hwrap & _).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [_ Hai].
  pose proof ((mtg_wrap _ _) _ ((m0g_idle _ _) _ H0)) as Hw1. change (0 <= RtDeflate14.d_wrap t <= 2) in Hw1.
  (* B3: raw (wrap 0) leaves INIT_STATE for BUSY_STATE with no header; the other arms read no wrap *)
  unfold s5_body, RtDeflate14.deflate_body.
  rewrite Hai, <- Hstat, Hwrap.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change RtDeflate14.INIT_STATE with
    ubsan_halts.Z.DeflateState.INIT_STATE.
  change RtDeflate14.GZIP_STATE with ubsan_halts.Z.DeflateState.GZIP_STATE.
  try rewrite !andb_false_r.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb
    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s)) 0)) eqn:Ef.
  { exists Z_BUF_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg_g _ _ He)]. }
  cbv beta iota zeta.
  try rewrite <- Hstat.
  destruct Hst as [Ei|[Eb|[Efs|Egz]]].
  4:{ (* GZIP_STATE (statement r3, wrap 2; the gzhead = Z_NULL arm, the only one either model has): the gzip header,
         then the block driver if it all went out *)
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Egz; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Egz; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Egz. change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Egz. try change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.GZIP_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with true. cbv beta iota
      zeta.
    pose proof (pair_gzip_header_l0_g s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt0_inv_frame_g w m) t (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) F1 F2 F3 F4 F5 F6
      (rt_gzhdr_matches t)
                  (eq_trans (flush_pending_symnext _) eq_refl) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.gzip_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_gzip_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.gzip_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      exact ((br_blocks_l0_all_g w m) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 Hb2 Enz). }
  - (* INIT_STATE: the zlib header, then the block driver if it all went out *)
    rewrite Ei. change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with true.
      cbv beta iota zeta.
    destruct (Z.eqb_spec (RtDeflate14.d_wrap t) 0) as [Wz|Wz]; cbn [andb]; cbv beta iota zeta.
    * (* B3, raw (wrap 0): BUSY_STATE with no header, then the block driver *)
      assert (Hrel' : dst_rel (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)
        (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t) pre_out pre_in)
        by exact (dst_rel_set_status s t pre_out pre_in ubsan_halts.Z.DeflateState.BUSY_STATE RtDeflate14.BUSY_STATE
          eq_refl Hrel).
      assert (Hmt' : mt0_inv_g w m (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t)) by exact ((mt0_set_status_g w m)
        t RtDeflate14.BUSY_STATE H0).
      assert (He' : em_core_b0_w (ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE)) by
        exact (e0_set_status_g s ubsan_halts.Z.DeflateState.BUSY_STATE He).
      change (ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateState.set_status s
        ubsan_halts.Z.DeflateState.BUSY_STATE)) with ubsan_halts.Z.DeflateState.BUSY_STATE.
      change (RtDeflate14.d_status (RtDeflate14.setD_status RtDeflate14.BUSY_STATE t)) with RtDeflate14.BUSY_STATE.
      change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false. change
        (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false.
      change (Z.eqb RtDeflate14.BUSY_STATE RtDeflate14.INIT_STATE) with false. change (Z.eqb RtDeflate14.BUSY_STATE
        RtDeflate14.GZIP_STATE) with false.
      cbv beta iota zeta.
      exact ((br_blocks_l0_all_g w m) _ _ pre_out pre_in flush Hfl Hrel' Hmt' He' Hp).
    * (* zlib (wrap 1): the header *)
    try rewrite <- Hstat. rewrite ?Ei. try change (Z.eqb ubsan_halts.Z.DeflateState.INIT_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with true. cbv beta iota zeta.
    pose proof (pair_zlib_header_l0_g s t pre_out pre_in Hrel He Hp) as Hh. cbv zeta in Hh.
    destruct Hh as (Hrel2 & Hsnd & Hb2).
    destruct (BrDeflate.rt_hdr_frame t) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    pose proof ((mt0_inv_frame_g w m) t (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) F1 F2 F3 F4 F5 F6
      (rt_hdr_matches t)
                  (eq_trans (flush_pending_symnext _) (zlib_header_symnext t)) H0)
      as Hmt2.
    revert Hrel2 Hsnd Hb2.
    destruct (negb (Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts (RtDeflate14.flush_pending
      (RtDeflate14.zlib_header t))))) =? 0)) eqn:Enz;
      intros Hrel2 Hsnd Hb2;
      destruct (ubsan_halts.Z.Deflate.deflate_zlib_header s) as [s2 r] eqn:Eh; rewrite ?Eh in Hsnd, Hrel2, Hb2;
      cbn [fst snd] in Hsnd, Hrel2, Hb2; subst r; cbv beta iota.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel2|]. split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt2) | exact Hb2].
    + change (dst_rel s2 (RtDeflate14.flush_pending (RtDeflate14.zlib_header t)) pre_out pre_in) in Hrel2.
      rewrite (DZHeader.pend_zlen _ _ _ _ Hrel2) in Enz. apply negb_false_iff, Z.eqb_eq in Enz.
      assert (Hbusy : ubsan_halts.Z.DeflateState.ds_status s2 = ubsan_halts.Z.DeflateState.BUSY_STATE).
      { destruct (dst_rel_geom _ _ _ _ Hrel2) as (_ & E & _). rewrite E. apply rt_hdr_status. }
      rewrite Hbusy. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with
        false. cbv beta iota.
      exact ((br_blocks_l0_all_g w m) s2 _ pre_out pre_in flush Hfl Hrel2 Hmt2 Hb2 Enz).
  -
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Eb; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Eb; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Eb. change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with false.
      cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Eb. try change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.BUSY_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false. cbv beta
      iota.
    exact ((br_blocks_l0_all_g w m) s t pre_out pre_in flush Hfl Hrel H0 He Hp).
  -
    assert (S0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then ubsan_halts.Z.DeflateState.set_status s ubsan_halts.Z.DeflateState.BUSY_STATE else s) = s) by
                    (rewrite Efs; reflexivity).
    assert (R0 : (if (ubsan_halts.Z.DeflateState.ds_status s =? ubsan_halts.Z.DeflateState.INIT_STATE) &&
      (RtDeflate14.d_wrap t =? 0)
                  then RtDeflate14.setD_status RtDeflate14.BUSY_STATE t else t) = t) by (rewrite Efs; reflexivity).
    rewrite ?S0, ?R0.
    rewrite Efs. change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.INIT_STATE) with
      false. cbn [andb]. cbv beta iota zeta.
    try rewrite <- Hstat. rewrite ?Efs. try change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE
      ubsan_halts.Z.DeflateState.INIT_STATE) with false.
    change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.GZIP_STATE) with false. cbv beta
      iota.
    exact ((br_blocks_l0_all_g w m) s t pre_out pre_in flush Hfl Hrel H0 He Hp).
Qed.

Theorem m4b_call_mt0m_g : forall w m s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> mt0_inv_g w m t -> em_core_b0_w s ->
  (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
    ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros w m s t pre_out pre_in flush Hfl Hrel H0 Hb Hst Hao.
  pose proof (m2f_range _ Hfl) as Hr.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & Hlf).
  destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
  assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false).
  { unfold ubsan_halts.Z.Deflate.deflateStateCheck. destruct Hst as [E|[E|[E|E]]]; rewrite E; reflexivity. }
  rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
  assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
  assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
  assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
  unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
  rewrite <- Hstat, <- Hlf.
  change RtDeflate14.FINISH_STATE with ubsan_halts.Z.DeflateState.FINISH_STATE. change Base.Z_FINISH with Z_FINISH.
  destruct (Z.eqb (ubsan_halts.Z.DeflateState.ds_status s) ubsan_halts.Z.DeflateState.FINISH_STATE && negb (Z.eqb flush
    Z_FINISH)) eqn:Efin.
  { exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [left; exact H0 | exact (e0_msg_g _ _ Hb)]. }
  cbv zeta.
  pose proof (dst_rel_set_last_flush s t pre_out pre_in flush flush eq_refl Hrel) as Hrel0.
  pose proof ((mt0_set_lastflush_g w m) t flush H0) as Hmt0.
  pose proof (e0_set_last_flush_g s flush Hb) as Hb0.
  set (s0 := ubsan_halts.Z.DeflateState.set_last_flush s flush) in *. set (t0 := RtDeflate14.setD_lastflush flush t) in
    *.
  rewrite (DZHeader.pend_zlen _ _ _ _ Hrel0).
  destruct (negb (ubsan_halts.Z.DeflateState.ds_pending s0 =? 0)) eqn:Ep.
  - destruct (em_core_b0_facts_g s0 Hb0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    pose proof (dst_flush_pending_b s0 t0 pre_out pre_in Hrel0 F1 F2 F3 F4 F5 F6 F7) as Hrel1.
    pose proof (em_core_b0_fp_g s0 Hb0) as Hb1.
    pose proof ((mt0_fp_g w m) t0 Hmt0) as Hmt1.
    destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
    rewrite Ha1.
    destruct (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending s0)) =? 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush _ _ pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt0_set_lastflush_g w m) _ (-1) Hmt1) | exact (e0_set_last_flush_g _ (-1) Hb1)].
    + destruct F2 as (G1 & _ & G3 & _).
      destruct (fp_facts7 s0 F3 F4 F5 F6 G1 G3 F7) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
      assert (Hp1 : ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateLz.flush_pending s0) = 0) by exact
        (proj1 (P9 (proj1 (Z.eqb_neq _ _) Ez))).
      assert (Est1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.ds_status s).
      { rewrite flush_pending_shape. bw6_fields. unfold s0. autorewrite with s5f_last_flush. reflexivity. }
      assert (Hst1 : ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
        ubsan_halts.Z.DeflateState.INIT_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.FINISH_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status (ubsan_halts.Z.DeflateLz.flush_pending s0) =
                       ubsan_halts.Z.DeflateState.GZIP_STATE) by (rewrite Est1; exact Hst).
      exact ((m4b_body_l0m_g w m) _ _ pre_out pre_in flush Hfl Hrel1 Hmt1 Hb1 Hp1 Hst1).
  - apply negb_false_iff, Z.eqb_eq in Ep.
    destruct (dst_rel_avail _ _ _ _ Hrel0) as [_ Hai0].
    rewrite Hai0.
    change RtDeflate14.RANK with ubsan_halts.Z.Deflate.RANK.
    destruct ((ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s0) =? 0) &&
      (ubsan_halts.Z.Deflate.RANK flush <=? ubsan_halts.Z.Deflate.RANK (ubsan_halts.Z.DeflateState.ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:Er.
    + exists Z_BUF_ERROR, t0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (dst_rel_msg _ _ _ _ _ Hrel0)|]. split; [left; exact Hmt0 | exact (e0_msg_g _ _ Hb0)].
    + assert (Est0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.ds_status s) by (unfold s0;
      autorewrite with s5f_last_flush; reflexivity).
      assert (Hst0 : ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.INIT_STATE \/
        ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.BUSY_STATE
                     \/ ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.FINISH_STATE \/
                       ubsan_halts.Z.DeflateState.ds_status s0 = ubsan_halts.Z.DeflateState.GZIP_STATE)
        by (rewrite Est0; exact Hst).
      exact ((m4b_body_l0m_g w m) _ _ pre_out pre_in flush Hfl Hrel0 Hmt0 Hb0 Ep Hst0).
Qed.

(** From the after-trailer state: Z_NO_FLUSH / Z_FINISH are IRelCallL0T's [m4b_call_fin0_g]; any other flush meets
    FINISH_STATE (Z_STREAM_ERROR on both sides). *)
Theorem m4b_call_fin0m_g : forall w m s t pre_out pre_in flush,
  m2f flush -> dst_rel s t pre_out pre_in -> fin0_inv_g w m t -> em_core_b0_w s -> 0 <
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ (mt0_inv_g w m t' \/ fin0_inv_g w m t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros w m s t pre_out pre_in flush [H0|[H4|Hm]] Hrel Hfin Hb Hao.
  - exact ((m4b_call_fin0_g w m) s t pre_out pre_in flush (or_introl H0) Hrel Hfin Hb Hao).
  - exact ((m4b_call_fin0_g w m) s t pre_out pre_in flush (or_intror H4) Hrel Hfin Hb Hao).
  - pose proof Hfin as (Fw & Fst & Fla & Fmt).
    pose proof (m2f_range flush (or_intror (or_intror Hm))) as Hr.
    destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
    destruct (dst_rel_avail _ _ _ _ Hrel) as [Ha _].
    assert (Hs0 : ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) by (rewrite Hstat;
      exact Fst).
    assert (Hck : ubsan_halts.Z.Deflate.deflateStateCheck s = false) by (unfold ubsan_halts.Z.Deflate.deflateStateCheck;
      rewrite Hs0; reflexivity).
    rewrite (s5_core_eq_g s flush Hck Hr ltac:(lia)).
    assert (Ea0 : (RtDeflate14.zs_availout (RtDeflate14.d_strm t) =? 0) = false) by (apply Z.eqb_neq; rewrite Ha; lia).
    assert (E2 : Z.ltb Base.Z_BLOCK flush = false) by (apply Z.ltb_ge; exact (proj2 Hr)).
    assert (E3 : Z.ltb flush 0 = false) by (apply Z.ltb_ge; lia).
    unfold RtDeflate14.deflate. rewrite E2, E3, Ea0. cbn [orb].
    rewrite Fst, Hs0.
    assert (Ef : (flush =? Z_FINISH) = false) by (apply Z.eqb_neq; destruct Hm as [->|[->|[->| ->]]]; discriminate).
    change Base.Z_FINISH with Z_FINISH. rewrite Ef.
    change (Z.eqb ubsan_halts.Z.DeflateState.FINISH_STATE ubsan_halts.Z.DeflateState.FINISH_STATE) with true. change
      (Z.eqb RtDeflate14.FINISH_STATE RtDeflate14.FINISH_STATE) with true.
    cbn [andb negb].
    exists Z_STREAM_ERROR, t. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (dst_rel_msg _ _ _ _ _ Hrel)|]. split; [right; exact Hfin | exact (e0_msg_g _ _ Hb)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  M4b at level 0, the six flushes                                       *)
(* ------------------------------------------------------------------------- *)

(** IRelCallL0.M4b_call_l0_g with [m2f flush] (IRelCallM5T: Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH,
    Z_FULL_FLUSH, Z_FINISH, Z_BLOCK) for its [flush = Z_NO_FLUSH \/ flush = Z_FINISH]; nothing else changes. *)
Definition M4b_call_l0m_g (gw gm : Z) : Prop :=
  forall s t pre_out pre_in flush,
    m2f flush ->
    dst_rel s t pre_out pre_in -> rt_bi_g gw gm t -> em_core_b0_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt0_inv_g gw gm t' \/ fin0_inv_g gw gm t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Theorem m4b_call_l0m_g : forall w m, (M4b_call_l0m_g w m).
Proof.
  intros w m s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof (e0w_level s Hb) as L0.
  destruct ((rt_bi_l0_g w m) t Hm ltac:(rewrite <- Hlev; exact L0)) as [H0|Hf].
  - exact ((m4b_call_mt0m_g w m) s t pre_out pre_in flush Hfl Hrel H0 Hb Hst Hao).
  - exact ((m4b_call_fin0m_g w m) s t pre_out pre_in flush Hfl Hrel Hf Hb Hao).
Qed.

(** The new form contains the old one (consumer check: IRelCallL0T's statement is the two-flush instance). *)
Theorem m4b_call_l0_of_m_g : forall w m, (M4b_call_l0m_g w m) -> (M4b_call_l0_g w m).
Proof.
  intros w m H s t pre_out pre_in flush Hfl.
  assert (Hm : m2f flush) by (destruct Hfl as [E|E]; [left | right; left]; exact E).
  exact (H s t pre_out pre_in flush Hm).
Qed.
