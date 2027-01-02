(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelParamsE — J2-M6 piece E: deflateParams' parameter change, S5 against RT (pc-inflate,           )

    What deflateParams does after its flush (or without one): S5's
    [set_strategy (if level changes then dparams_set_level s level else s) strategy] (GzDP/DP_Model) against RT's
    [params_set level strategy] (Spec/PngModel/DeflateParams).  On the way out of level 0 with [matches <> 0] the hash
    is slid (matches = 1, MLz.m_slide_hash) or cleared (MLz.m_clear_hash) and [matches] zeroed (DStWin.dst_step_m);
    then the level and its four configuration numbers (S5's [configuration_table] = RT's [cfg_*] rows), then the
    strategy.  Also the two tables' agreements: [cfunc_id] against [cfg_func], [configuration_table] against the
    [cfg_*] rows. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2
  Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6
  Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3
  Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff
  Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStTrip Core.Bridge.DEmit.DStTail
  Core.Bridge.DEmit.DStored Core.Bridge.DEmit.DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit Core.Bridge.DEmit.DStWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The tables                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma cfunc_dfn : forall a b,
  (DP_Model.cfunc_id a =? DP_Model.cfunc_id b) = PngModel.DeflateParams.dfn_eqb (Chunk.cfg_func a) (Chunk.cfg_func b).
Proof.
  intros a b. unfold DP_Model.cfunc_id, Chunk.cfg_func.
  destruct (a =? 0), (b =? 0), (a <=? 3), (b <=? 3); reflexivity.
Qed.

Lemma cfg_table : forall lv, 0 <= lv <= 9 ->
  ubsan_halts.Z.DeflateLz.configuration_table lv
  = (Chunk.cfg_good_length lv, Chunk.cfg_max_lazy lv, Chunk.cfg_nice_length lv, Chunk.cfg_max_chain lv).
Proof.
  intros lv H.
  assert (E : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
    by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Frames of the parameter setters                                       *)
(* ------------------------------------------------------------------------- *)

Ltac geom_proj :=
  cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.d_ts
    RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.setD_cfg
       PngModel.DeflateParams.dg_set_level PngModel.DeflateParams.dg_set_strategy
       Chunk.dg_level Chunk.dg_strategy Chunk.dg_wrap Chunk.dg_w_bits Chunk.dg_w_size Chunk.dg_w_mask
         Chunk.dg_window_size
       Chunk.dg_hash_bits Chunk.dg_hash_size Chunk.dg_hash_mask Chunk.dg_hash_shift Chunk.dg_lit_bufsize
       Chunk.dg_pending_buf_bytes Chunk.dg_pending_buf_size Chunk.dg_sym_buf_off Chunk.dg_sym_end Chunk.dg_max_dist
       Chunk.dg_good_match Chunk.dg_max_lazy_match Chunk.dg_nice_match Chunk.dg_max_chain_length] in *.

Lemma dst_rel_set_strategy : forall s t po pi sg, dst_rel s t po pi ->
  dst_rel (ubsan_halts.Z.DeflateState.set_strategy s sg) (RtDeflate14.setD_cfg (PngModel.DeflateParams.dg_set_strategy
    sg (RtDeflate14.d_cfg t)) t) po pi.
Proof.
  intros s t po pi sg H. apply m_dst_split in H as [Hl Hn]. apply m_dst_split. split.
  - unfold lz_rel in *. cbv zeta in *. geom_proj. autorewrite with s5f_strategy. exact Hl.
  - unfold nl_rel, geom_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, ubsan_halts.Z.DeflateState.sym_buf_get,
    ubsan_halts.Z.DeflateState.cs_output in *.
    cbv zeta in *. geom_proj. autorewrite with s5f_strategy.
    and_hyps. and_goal; first [assumption | reflexivity].
Qed.

(** [dparams_set_level]'s level-and-table part. *)
Definition s5_set_cfg (s : ubsan_halts.Z.DeflateState.deflate_state) (lv : Z) : ubsan_halts.Z.DeflateState.deflate_state
  :=
  let s := ubsan_halts.Z.DeflateState.set_level s lv in
  let '(good, lazy, nice, chain) := ubsan_halts.Z.DeflateLz.configuration_table lv in
  let s := ubsan_halts.Z.DeflateState.set_max_lazy_match s lazy in
  let s := ubsan_halts.Z.DeflateState.set_good_match s good in
  let s := ubsan_halts.Z.DeflateState.set_nice_match s nice in
  ubsan_halts.Z.DeflateState.set_max_chain_length s chain.

Lemma dst_rel_set_cfg : forall s t po pi lv, 0 <= lv <= 9 -> dst_rel s t po pi ->
  dst_rel (s5_set_cfg s lv) (RtDeflate14.setD_cfg (PngModel.DeflateParams.dg_set_level lv (RtDeflate14.d_cfg t)) t) po
    pi.
Proof.
  intros s t po pi lv Hlv H. unfold s5_set_cfg. rewrite (cfg_table lv Hlv). cbv beta iota zeta.
  apply m_dst_split in H as [Hl Hn]. apply m_dst_split. split.
  - unfold lz_rel in *. cbv zeta in *. geom_proj.
    autorewrite with s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match s5f_max_chain_length. exact Hl.
  - unfold nl_rel, geom_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, ubsan_halts.Z.DeflateState.sym_buf_get,
    ubsan_halts.Z.DeflateState.cs_output in *.
    cbv zeta in *. geom_proj.
    autorewrite with s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match s5f_max_chain_length.
    and_hyps. and_goal; first [assumption | reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The hash on the way out of level 0                                    *)
(* ------------------------------------------------------------------------- *)

Lemma dst_rel_slide_m0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_matches (ubsan_halts.Z.DeflateLz.slide_hash s) 0)
          (RtDeflate14.setD_ts (PngModel.Trees.set_matches 0 (RtDeflate14.d_ts t)) (RtDeflate14.setD_ls
            (RtDeflate14.slide_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)) po pi.
Proof.
  intros w m s t po pi H Hc.
  pose proof H as (Hg & Hlz & _).
  destruct ((m_slide_hash_g w m) s t Hlz ((m_s5_geom_cf_g w m) s t Hg Hc) Hc) as (Hl & Hv).
  apply (dst_step_m s); [exact H | | exact (lz_rel_matches _ _ 0 Hl)].
  unfold nonlz_view, ubsan_halts.Z.DeflateLz.slide_hash. cbv zeta. autorewrite with s5f_matches s5f_prev s5f_head.
    reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma dst_rel_slide_m0 : forall s t po pi, dst_rel s t po pi -> cfg_facts (RtDeflate14.d_cfg t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_matches (ubsan_halts.Z.DeflateLz.slide_hash s) 0)
          (RtDeflate14.setD_ts (PngModel.Trees.set_matches 0 (RtDeflate14.d_ts t)) (RtDeflate14.setD_ls
            (RtDeflate14.slide_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)) po pi.
Proof.
  intros. first [ eapply (dst_rel_slide_m0_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (dst_rel_slide_m0_g 15 8); via_g_close ].
Qed.

Lemma dst_rel_clear_m0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_matches (ubsan_halts.Z.DeflateLz.clear_hash s) 0)
          (RtDeflate14.setD_ts (PngModel.Trees.set_matches 0 (RtDeflate14.d_ts t)) (RtDeflate14.setD_ls
            (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)) po pi.
Proof.
  intros w m s t po pi H Hc.
  pose proof H as (Hg & Hlz & _).
  destruct ((m_clear_hash_g w m) s t Hlz ((m_s5_geom_cf_g w m) s t Hg Hc) Hc) as (Hl & Hv).
  apply (dst_step_m s); [exact H | | exact (lz_rel_matches _ _ 0 Hl)].
  unfold nonlz_view, ubsan_halts.Z.DeflateLz.clear_hash. cbv zeta. autorewrite with s5f_matches s5f_head. reflexivity.
Qed.
Lemma dst_rel_clear_m0 : forall s t po pi, dst_rel s t po pi -> cfg_facts (RtDeflate14.d_cfg t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_matches (ubsan_halts.Z.DeflateLz.clear_hash s) 0)
          (RtDeflate14.setD_ts (PngModel.Trees.set_matches 0 (RtDeflate14.d_ts t)) (RtDeflate14.setD_ls
            (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t)) po pi.
Proof.
  intros. first [ eapply (dst_rel_clear_m0_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (dst_rel_clear_m0_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The parameter change                                                  *)
(* ------------------------------------------------------------------------- *)

(** S5's part of deflateParams after the flush (DP_Model's [None] arm). *)
Definition s5_params_set (s : ubsan_halts.Z.DeflateState.deflate_state) (lv sg : Z) :
  ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strategy (if negb (ubsan_halts.Z.DeflateState.ds_level s =? lv) then
    DP_Model.dparams_set_level s lv else s) sg.

Lemma dparams_set_level_eq : forall s lv,
  DP_Model.dparams_set_level s lv
  = s5_set_cfg (if (ubsan_halts.Z.DeflateState.ds_level s =? 0) && negb (ubsan_halts.Z.DeflateState.ds_matches s =? 0)
                then ubsan_halts.Z.DeflateState.set_matches (if ubsan_halts.Z.DeflateState.ds_matches s =? 1 then
                  ubsan_halts.Z.DeflateLz.slide_hash s else ubsan_halts.Z.DeflateLz.clear_hash s) 0
                else s) lv.
Proof. intros s lv. reflexivity. Qed.

Theorem pair_params_set_g : forall w m s t po pi lv sg,
  dst_rel s t po pi -> cfg_facts_g w m (RtDeflate14.d_cfg t) -> 0 <= lv <= 9 ->
  dst_rel (s5_params_set s lv sg) (PngModel.DeflateParams.params_set lv sg t) po pi.
Proof.
  intros w m s t po pi lv sg H Hc Hlv.
  destruct ((rel_view_g w m) _ _ _ _ H Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Em & _).
  destruct (dst_rel_geom _ _ _ _ H) as (Hlev & _).
  unfold s5_params_set, PngModel.DeflateParams.params_set. cbv zeta.
  rewrite <- Hlev, <- Em.
  destruct (negb (ubsan_halts.Z.DeflateState.ds_level s =? lv)) eqn:El.
  - rewrite dparams_set_level_eq.
    destruct ((ubsan_halts.Z.DeflateState.ds_level s =? 0) && negb (ubsan_halts.Z.DeflateState.ds_matches s =? 0))
      eqn:E0.
    + destruct (ubsan_halts.Z.DeflateState.ds_matches s =? 1) eqn:E1.
      * exact (dst_rel_set_strategy _ _ po pi sg
                 (dst_rel_set_cfg _ _ po pi lv Hlv ((dst_rel_slide_m0_g w m) s t po pi H Hc))).
      * exact (dst_rel_set_strategy _ _ po pi sg
                 (dst_rel_set_cfg _ _ po pi lv Hlv ((dst_rel_clear_m0_g w m) s t po pi H Hc))).
    + exact (dst_rel_set_strategy _ _ po pi sg (dst_rel_set_cfg _ _ po pi lv Hlv H)).
  - exact (dst_rel_set_strategy s t po pi sg H).
Qed.
Theorem pair_params_set : forall s t po pi lv sg,
  dst_rel s t po pi -> cfg_facts (RtDeflate14.d_cfg t) -> 0 <= lv <= 9 ->
  dst_rel (s5_params_set s lv sg) (PngModel.DeflateParams.params_set lv sg t) po pi.
Proof.
  intros. first [ eapply (pair_params_set_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_params_set_g 15 8); via_g_close ].
Qed.
