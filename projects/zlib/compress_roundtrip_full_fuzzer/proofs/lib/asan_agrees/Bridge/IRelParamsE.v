(** * Bridge.IRelParamsE — J2-M6 piece E: deflateParams' parameter change, S5 against RT (pc-inflate,           )

    What deflateParams does after its flush (or without one): S5's
    [set_strategy (if level changes then dparams_set_level s level else s) strategy] (GzDP/DP_Model) against RT's
    [params_set level strategy] (Spec/PngModel/DeflateParams).  On the way out of level 0 with [matches <> 0] the hash
    is slid (matches = 1, MLz.m_slide_hash) or cleared (MLz.m_clear_hash) and [matches] zeroed (DStWin.dst_step_m);
    then the level and its four configuration numbers (S5's [configuration_table] = RT's [cfg_*] rows), then the
    strategy.  Also the two tables' agreements: [cfunc_id] against [cfg_func], [configuration_table] against the
    [cfg_*] rows. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill1 MFill2 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG DStTrip DStTail DStored DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs DZHeader DStKit DStWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MLz MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module RDP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.DeflateParams.
(* kitfix4 alias stage: Module DPM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzDP.DP_Model expanded *)

(* ------------------------------------------------------------------------- *)
(* 1.  The tables                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma cfunc_dfn : forall a b,
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDP.DP_Model.cfunc_id a =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDP.DP_Model.cfunc_id b) = RDP.dfn_eqb (RC.cfg_func a) (RC.cfg_func b).
Proof.
  intros a b. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDP.DP_Model.cfunc_id, RC.cfg_func.
  destruct (a =? 0), (b =? 0), (a <=? 3), (b <=? 3); reflexivity.
Qed.

Lemma cfg_table : forall lv, 0 <= lv <= 9 ->
  DL.configuration_table lv
  = (RC.cfg_good_length lv, RC.cfg_max_lazy lv, RC.cfg_nice_length lv, RC.cfg_max_chain lv).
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
  cbn [RD.d_cfg RD.d_status RD.d_wrap RD.d_lastflush RD.d_ts RD.d_ls RD.d_strm RD.setD_cfg
       RDP.dg_set_level RDP.dg_set_strategy
       RC.dg_level RC.dg_strategy RC.dg_wrap RC.dg_w_bits RC.dg_w_size RC.dg_w_mask RC.dg_window_size
       RC.dg_hash_bits RC.dg_hash_size RC.dg_hash_mask RC.dg_hash_shift RC.dg_lit_bufsize
       RC.dg_pending_buf_bytes RC.dg_pending_buf_size RC.dg_sym_buf_off RC.dg_sym_end RC.dg_max_dist
       RC.dg_good_match RC.dg_max_lazy_match RC.dg_nice_match RC.dg_max_chain_length] in *.

Lemma dst_rel_set_strategy : forall s t po pi sg, dst_rel s t po pi ->
  dst_rel (DS.set_strategy s sg) (RD.setD_cfg (RDP.dg_set_strategy sg (RD.d_cfg t)) t) po pi.
Proof.
  intros s t po pi sg H. apply m_dst_split in H as [Hl Hn]. apply m_dst_split. split.
  - unfold lz_rel in *. cbv zeta in *. geom_proj. autorewrite with s5f_strategy. exact Hl.
  - unfold nl_rel, geom_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, DS.sym_buf_get, DS.cs_output in *.
    cbv zeta in *. geom_proj. autorewrite with s5f_strategy.
    and_hyps. and_goal; first [assumption | reflexivity].
Qed.

(** [dparams_set_level]'s level-and-table part. *)
Definition s5_set_cfg (s : DS.deflate_state) (lv : Z) : DS.deflate_state :=
  let s := DS.set_level s lv in
  let '(good, lazy, nice, chain) := DL.configuration_table lv in
  let s := DS.set_max_lazy_match s lazy in
  let s := DS.set_good_match s good in
  let s := DS.set_nice_match s nice in
  DS.set_max_chain_length s chain.

Lemma dst_rel_set_cfg : forall s t po pi lv, 0 <= lv <= 9 -> dst_rel s t po pi ->
  dst_rel (s5_set_cfg s lv) (RD.setD_cfg (RDP.dg_set_level lv (RD.d_cfg t)) t) po pi.
Proof.
  intros s t po pi lv Hlv H. unfold s5_set_cfg. rewrite (cfg_table lv Hlv). cbv beta iota zeta.
  apply m_dst_split in H as [Hl Hn]. apply m_dst_split. split.
  - unfold lz_rel in *. cbv zeta in *. geom_proj.
    autorewrite with s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match s5f_max_chain_length. exact Hl.
  - unfold nl_rel, geom_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, DS.sym_buf_get, DS.cs_output in *.
    cbv zeta in *. geom_proj.
    autorewrite with s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match s5f_max_chain_length.
    and_hyps. and_goal; first [assumption | reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The hash on the way out of level 0                                    *)
(* ------------------------------------------------------------------------- *)

Lemma dst_rel_slide_m0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RD.d_cfg t) ->
  dst_rel (DS.set_matches (DL.slide_hash s) 0)
          (RD.setD_ts (RT.set_matches 0 (RD.d_ts t)) (RD.setD_ls (RD.slide_hash (RD.d_cfg t) (RD.d_ls t)) t)) po pi.
Proof.
  intros w m s t po pi H Hc.
  pose proof H as (Hg & Hlz & _).
  destruct ((m_slide_hash_g w m) s t Hlz ((m_s5_geom_cf_g w m) s t Hg Hc) Hc) as (Hl & Hv).
  apply (dst_step_m s); [exact H | | exact (lz_rel_matches _ _ 0 Hl)].
  unfold nonlz_view, DL.slide_hash. cbv zeta. autorewrite with s5f_matches s5f_prev s5f_head. reflexivity.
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

Lemma dst_rel_slide_m0 : forall s t po pi, dst_rel s t po pi -> cfg_facts (RD.d_cfg t) ->
  dst_rel (DS.set_matches (DL.slide_hash s) 0)
          (RD.setD_ts (RT.set_matches 0 (RD.d_ts t)) (RD.setD_ls (RD.slide_hash (RD.d_cfg t) (RD.d_ls t)) t)) po pi.
Proof.
  intros. first [ eapply (dst_rel_slide_m0_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (dst_rel_slide_m0_g 15 8); via_g_close ].
Qed.

Lemma dst_rel_clear_m0_g : forall w m s t po pi, dst_rel s t po pi -> cfg_facts_g w m (RD.d_cfg t) ->
  dst_rel (DS.set_matches (DL.clear_hash s) 0)
          (RD.setD_ts (RT.set_matches 0 (RD.d_ts t)) (RD.setD_ls (RD.clear_hash (RD.d_cfg t) (RD.d_ls t)) t)) po pi.
Proof.
  intros w m s t po pi H Hc.
  pose proof H as (Hg & Hlz & _).
  destruct ((m_clear_hash_g w m) s t Hlz ((m_s5_geom_cf_g w m) s t Hg Hc) Hc) as (Hl & Hv).
  apply (dst_step_m s); [exact H | | exact (lz_rel_matches _ _ 0 Hl)].
  unfold nonlz_view, DL.clear_hash. cbv zeta. autorewrite with s5f_matches s5f_head. reflexivity.
Qed.
Lemma dst_rel_clear_m0 : forall s t po pi, dst_rel s t po pi -> cfg_facts (RD.d_cfg t) ->
  dst_rel (DS.set_matches (DL.clear_hash s) 0)
          (RD.setD_ts (RT.set_matches 0 (RD.d_ts t)) (RD.setD_ls (RD.clear_hash (RD.d_cfg t) (RD.d_ls t)) t)) po pi.
Proof.
  intros. first [ eapply (dst_rel_clear_m0_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (dst_rel_clear_m0_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The parameter change                                                  *)
(* ------------------------------------------------------------------------- *)

(** S5's part of deflateParams after the flush (DP_Model's [None] arm). *)
Definition s5_params_set (s : DS.deflate_state) (lv sg : Z) : DS.deflate_state :=
  DS.set_strategy (if negb (DS.ds_level s =? lv) then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDP.DP_Model.dparams_set_level s lv else s) sg.

Lemma dparams_set_level_eq : forall s lv,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDP.DP_Model.dparams_set_level s lv
  = s5_set_cfg (if (DS.ds_level s =? 0) && negb (DS.ds_matches s =? 0)
                then DS.set_matches (if DS.ds_matches s =? 1 then DL.slide_hash s else DL.clear_hash s) 0
                else s) lv.
Proof. intros s lv. reflexivity. Qed.

Theorem pair_params_set_g : forall w m s t po pi lv sg,
  dst_rel s t po pi -> cfg_facts_g w m (RD.d_cfg t) -> 0 <= lv <= 9 ->
  dst_rel (s5_params_set s lv sg) (RDP.params_set lv sg t) po pi.
Proof.
  intros w m s t po pi lv sg H Hc Hlv.
  destruct ((rel_view_g w m) _ _ _ _ H Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Em & _).
  destruct (dst_rel_geom _ _ _ _ H) as (Hlev & _).
  unfold s5_params_set, RDP.params_set. cbv zeta.
  rewrite <- Hlev, <- Em.
  destruct (negb (DS.ds_level s =? lv)) eqn:El.
  - rewrite dparams_set_level_eq.
    destruct ((DS.ds_level s =? 0) && negb (DS.ds_matches s =? 0)) eqn:E0.
    + destruct (DS.ds_matches s =? 1) eqn:E1.
      * exact (dst_rel_set_strategy _ _ po pi sg
                 (dst_rel_set_cfg _ _ po pi lv Hlv ((dst_rel_slide_m0_g w m) s t po pi H Hc))).
      * exact (dst_rel_set_strategy _ _ po pi sg
                 (dst_rel_set_cfg _ _ po pi lv Hlv ((dst_rel_clear_m0_g w m) s t po pi H Hc))).
    + exact (dst_rel_set_strategy _ _ po pi sg (dst_rel_set_cfg _ _ po pi lv Hlv H)).
  - exact (dst_rel_set_strategy s t po pi sg H).
Qed.
Theorem pair_params_set : forall s t po pi lv sg,
  dst_rel s t po pi -> cfg_facts (RD.d_cfg t) -> 0 <= lv <= 9 ->
  dst_rel (s5_params_set s lv sg) (RDP.params_set lv sg t) po pi.
Proof.
  intros. first [ eapply (pair_params_set_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (pair_params_set_g 15 8); via_g_close ].
Qed.
