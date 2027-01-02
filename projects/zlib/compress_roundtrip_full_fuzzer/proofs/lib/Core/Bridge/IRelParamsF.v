(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelParamsF — J2-M6 piece F: rt_bi and em_core_bl across deflateParams' parameter change
      (pc-inflate,           ; env81: option A, wrap 1 or 2)

    The transfers behind [IRelParamsG]'s two hypotheses.  The RT facts deflateParams' boundary gives (lookahead 0,
    strstart = block_start, no pending literal or symbol, prevlen / matchlen below MIN_MATCH, insert <= w_size,
    matches = 0) are explicit premises here; rt_bi r4 / r5 / r6 supplies them (            's RtParams* files,
    bd_sym, rt_ins).
    Part 1: levels 1-9 to levels 1-9 (RT [mt_inv], S5 [em_core_b]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStKit Core.Bridge.DEmit.DStTrip
  Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStored Core.Bridge.DEmit.DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallB
  Core.Bridge.IRelCallD Core.Bridge.IRelCallHG Core.Bridge.IRelCallT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0
  Core.Bridge.IRelParams Core.Bridge.IRelParamsE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The configuration after params_set                                    *)
(* ------------------------------------------------------------------------- *)

Lemma zdefl_id : forall lv, 0 <= lv <= 9 -> Chunk.zdefl_level lv = lv.
Proof. intros lv H. unfold Chunk.zdefl_level. destruct (Z.eqb_spec lv (-1)); lia. Qed.

(** B1: the same four facts over cf_geom_g (any window bits and memory level). *)
Lemma cfg_after_g : forall wr k w m sg0 lv sg, 0 <= lv <= 9 ->
  PngModel.DeflateParams.dg_set_strategy sg (PngModel.DeflateParams.dg_set_level lv (cf_geom_g wr k w m sg0)) =
    cf_geom_g wr lv w m sg.
Proof.
  intros wr k w m sg0 lv sg H. unfold PngModel.DeflateParams.dg_set_strategy, PngModel.DeflateParams.dg_set_level,
    cf_geom_g, Chunk.defl_geom_wrap.
  cbv zeta. cbn. rewrite (zdefl_id lv H). reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

(* Corollary of the general lemma above. *)
Lemma cfg_after : forall w k sg0 lv sg, 0 <= lv <= 9 ->
  PngModel.DeflateParams.dg_set_strategy sg (PngModel.DeflateParams.dg_set_level lv (cf_geom_s w k sg0)) = cf_geom_s w
    lv sg.
Proof.
  intros. first [ eapply cfg_after_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_after_g; via_g_close ].
Qed.

Lemma cfg_after_s_g : forall wr k w m sg0 sg, 0 <= k <= 9 ->
  PngModel.DeflateParams.dg_set_strategy sg (cf_geom_g wr k w m sg0) = cf_geom_g wr k w m sg.
Proof.
  intros wr k w m sg0 sg H. unfold PngModel.DeflateParams.dg_set_strategy, cf_geom_g, Chunk.defl_geom_wrap. cbv zeta.
    cbn. reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_after_s : forall w k sg0 sg, 0 <= k <= 9 ->
  PngModel.DeflateParams.dg_set_strategy sg (cf_geom_s w k sg0) = cf_geom_s w k sg.
Proof.
  intros. first [ eapply cfg_after_s_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_after_s_g; via_g_close ].
Qed.

Lemma cfg_level_g : forall wr lv w m sg, 0 <= lv <= 9 -> Chunk.dg_level (cf_geom_g wr lv w m sg) = lv.
Proof. intros wr lv w m sg H. unfold cf_geom_g, Chunk.defl_geom_wrap. cbn. exact (zdefl_id lv H). Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_level : forall w lv sg, 0 <= lv <= 9 -> Chunk.dg_level (cf_geom_s w lv sg) = lv.
Proof.
  intros. first [ eapply cfg_level_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_level_g; via_g_close ].
Qed.

Lemma cfg_strategy_g : forall wr lv w m sg, Chunk.dg_strategy (cf_geom_g wr lv w m sg) = sg.
Proof. intros. reflexivity. Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_strategy : forall w lv sg, Chunk.dg_strategy (cf_geom_s w lv sg) = sg.
Proof.
  intros. first [ eapply cfg_strategy_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_strategy_g; via_g_close ].
Qed.

(** At levels 1-9 params_set only moves the configuration. *)
(** At levels 1-9 params_set only moves the configuration. *)
Lemma params_l19_eq_g : forall gw gm t lv sg, mt_inv_g gw gm t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 0 <= lv
  <= 9 ->
  PngModel.DeflateParams.params_set lv sg t = RtDeflate14.setD_cfg (cf_geom_g (RtDeflate14.d_wrap t) lv gw gm sg) t.
Proof.
  intros gw gm t lv sg H L Hlv.
  pose proof ((mtg_cfg _ _) _ H) as Cfg. pose proof ((mtg_level _ _) _ H) as Lv.
  unfold PngModel.DeflateParams.params_set. cbv zeta.
  destruct (Z.eqb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) lv) as [E|E]; cbn [negb].
  - rewrite Cfg at 1. rewrite cfg_after_s_g by lia. subst lv. reflexivity.
  - replace ((Chunk.dg_level (RtDeflate14.d_cfg t) =? 0) && negb (PngModel.Trees.ts_matches (RtDeflate14.d_ts t) =? 0))
    with false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
    cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg]. rewrite Cfg at 1. rewrite cfg_after_g by lia.
    destruct t; reflexivity.
Qed.
Lemma params_l19_eq : forall t lv sg, mt_inv t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 0 <= lv <= 9 ->
  PngModel.DeflateParams.params_set lv sg t = RtDeflate14.setD_cfg (cf_geom_s (RtDeflate14.d_wrap t) lv sg) t.
Proof.
  intros. first [ eapply (params_l19_eq_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (params_l19_eq_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT: mt_inv at levels 1-9 to levels 1-9                                *)
(* ------------------------------------------------------------------------- *)

Theorem mt_inv_params_l19_g : forall gw gm t lv sg,
  mt_inv_g gw gm t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 1 <= lv <= 9 -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  (lv <= 3 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
   RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH /\ RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <
     Chunk.MIN_MATCH) ->
  mt_inv_g gw gm (PngModel.DeflateParams.params_set lv sg t).
Proof.
  intros gw gm t lv sg H L Hlv Hsg Hsf.
  rewrite ((params_l19_eq_g gw gm) t lv sg H L ltac:(lia)).
  pose proof ((mtg_cfg _ _) _ H) as Cfg.
  destruct H as [Geo Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ch, Ws, Md, Wm, Hm, Wp.
  constructor; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm].
  - exact Geo.
  - rewrite cfg_level_g by lia. lia.
  - rewrite cfg_level_g, cfg_strategy_g by lia. reflexivity.
  - exact Wr.
  - exact Rb.
  - constructor; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_ls].
    + exact Ch.
    + exact Ws.
    + exact Md.
    + rewrite Cfg in Wz. exact Wz.
    + exact Str.
    + exact Lk.
    + exact Rm.
    + exact Ins.
    + exact Wm.
    + exact Hm.
    + exact Wp.
  - rewrite cfg_level_g by lia. intros Hf.
    destruct (Z_le_gt_dec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [K|K].
    + exact (Fa K).
    + exact (Hsf Hf ltac:(lia)).
  - rewrite cfg_level_g by lia. intros Hs.
    destruct (Z_le_gt_dec 4 (Chunk.dg_level (RtDeflate14.d_cfg t))) as [K|K].
    + pose proof (Sl K) as S. unfold RiskIface.ms_slow_inv in *. rewrite Cfg in S. exact S.
    + destruct (Fa ltac:(lia)) as [F1 F2]. unfold RiskIface.ms_slow_inv. cbn [RtDeflate14.d_ls RtDeflate14.d_cfg
      RtDeflate14.setD_cfg].
      split; [left; exact F1 | intros E; lia].
  - exact Win.
  - exact Ma.
  - exact Ml.
  - exact Bs.
  - exact Hw.
  - exact Slid.
  - exact Inl.
  - exact Pend.
  - rewrite cfg_strategy_g. unfold cf_strat. exact Hsg.
Qed.
(* Corollary of the general lemma above. *)
Theorem mt_inv_params_l19 : forall t lv sg,
  mt_inv t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 1 <= lv <= 9 -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  (lv <= 3 -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
   RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH /\ RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <
     Chunk.MIN_MATCH) ->
  mt_inv (PngModel.DeflateParams.params_set lv sg t).
Proof.
  intros t lv sg Hm Hl Hlv Hsg Hml.
  apply (proj2 (mt_inv_g_15_8 _)). split.
  - exact (mt_inv_params_l19_g 15 8 t lv sg (mt_inv_to_g t Hm) Hl Hlv Hsg Hml).
  - assert (Ew : RtDeflate14.d_wrap (PngModel.DeflateParams.params_set lv sg t) = RtDeflate14.d_wrap t)
      by (unfold PngModel.DeflateParams.params_set; cbv zeta; repeat match goal with |- context [if ?c then _ else _] =>
        destruct c end;
          reflexivity).
    rewrite Ew. exact (mt_wrap t Hm).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  S5: em_core_b across the parameter setters                            *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_cfg_g : forall s lv sg, em_core_b_w s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b_w (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv) sg).
Proof.
  intros s lv sg [[Hc Hn] Hq] Hlv Hsg.
  unfold s5_set_cfg. destruct (ubsan_halts.Z.DeflateLz.configuration_table lv) as [[[g l] n] c]. cbv beta iota zeta.
  constructor; [|exact Hq]. split; [|exact Hn].
  (* the setters touch the level, the match limits and the strategy; every other field is Hc's own *)
  constructor; [exact Hlv | exact Hsg |
      exact (ecw_dt _ Hc) | exact (ecw_lbs _ Hc) | exact (ecw_lbs2 _ Hc) | exact (ecw_pbl _ Hc) |
      exact (ecw_symend _ Hc) | exact (ecw_pending _ Hc) | exact (ecw_pout _ Hc) | exact (ecw_biv _ Hc) |
      exact (ecw_bib _ Hc) | exact (ecw_pbb _ Hc) | exact (ecw_tout _ Hc) | exact (ecw_aout _ Hc) |
      exact (ecw_room _ Hc) | exact (ecw_sn _ Hc) | exact (ecw_nsym _ Hc) | exact (ecw_syms _ Hc) |
      exact (ecw_hist _ Hc) | exact (ecw_optlen _ Hc) | exact (ecw_statlen _ Hc) | exact (ecw_tl _ Hc) |
      exact (ecw_fc _ Hc) | exact (ecw_dl _ Hc) | exact (ecw_depth _ Hc) | exact (ecw_blc _ Hc)].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_cfg : forall s lv sg, em_core_b s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv) sg).
Proof.
  intros s lv sg H Hlv Hsg.
  apply (em_core_b_of_w (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv) sg)).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ H)))) as L0.
    unfold s5_set_cfg. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b_cfg_g s lv sg (em_core_b_to_w s H) Hlv Hsg).
Qed.

Lemma em_core_b_strat_g : forall s sg, em_core_b_w s -> 0 <= sg <= 4 -> em_core_b_w
  (ubsan_halts.Z.DeflateState.set_strategy s sg).
Proof.
  intros s sg [[Hc Hn] Hq] Hsg.
  constructor; [|exact Hq]. split; [|exact Hn].
  (* the setters touch the strategy only; every other field is Hc's own *)
  constructor; [exact (ecw_level _ Hc) | exact Hsg |
      exact (ecw_dt _ Hc) | exact (ecw_lbs _ Hc) | exact (ecw_lbs2 _ Hc) | exact (ecw_pbl _ Hc) |
      exact (ecw_symend _ Hc) | exact (ecw_pending _ Hc) | exact (ecw_pout _ Hc) | exact (ecw_biv _ Hc) |
      exact (ecw_bib _ Hc) | exact (ecw_pbb _ Hc) | exact (ecw_tout _ Hc) | exact (ecw_aout _ Hc) |
      exact (ecw_room _ Hc) | exact (ecw_sn _ Hc) | exact (ecw_nsym _ Hc) | exact (ecw_syms _ Hc) |
      exact (ecw_hist _ Hc) | exact (ecw_optlen _ Hc) | exact (ecw_statlen _ Hc) | exact (ecw_tl _ Hc) |
      exact (ecw_fc _ Hc) | exact (ecw_dl _ Hc) | exact (ecw_depth _ Hc) | exact (ecw_blc _ Hc)].
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_strat : forall s sg, em_core_b s -> 0 <= sg <= 4 -> em_core_b (ubsan_halts.Z.DeflateState.set_strategy s
  sg).
Proof.
  intros s sg H Hsg.
  apply (em_core_b_of_w (ubsan_halts.Z.DeflateState.set_strategy s sg)); [exact (proj1 (ec_lbs _ (proj1 (eb_core _
    H))))|].
  exact (em_core_b_strat_g s sg (em_core_b_to_w s H) Hsg).
Qed.

(** Levels 1-9 to levels 1-9: no hash change, only the level, its table numbers and the strategy. *)
(** Levels 1-9 to levels 1-9: no hash change, only the level, its table numbers and the strategy. *)
Theorem em_core_b_params_l19_g : forall s lv sg, em_core_b_w s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b_w (s5_params_set s lv sg).
Proof.
  intros s lv sg Hb Hlv Hsg. pose proof (em_core_b_level_g s Hb) as L.
  unfold s5_params_set.
  destruct (negb (ubsan_halts.Z.DeflateState.ds_level s =? lv)) eqn:E.
  - rewrite dparams_set_level_eq.
    replace ((ubsan_halts.Z.DeflateState.ds_level s =? 0) && negb (ubsan_halts.Z.DeflateState.ds_matches s =? 0)) with
      false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
    exact (em_core_b_cfg_g s lv sg Hb Hlv Hsg).
  - exact (em_core_b_strat_g s sg Hb Hsg).
Qed.
(* Corollary of the general lemma above. *)
Theorem em_core_b_params_l19 : forall s lv sg, em_core_b s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b (s5_params_set s lv sg).
Proof.
  intros s lv sg H Hlv Hsg.
  apply (em_core_b_of_w (s5_params_set s lv sg)).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ H)))) as L0.
    unfold s5_params_set, s5_set_cfg, DP_Model.dparams_set_level. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b_params_l19_g s lv sg (em_core_b_to_w s H) Hlv Hsg).
Qed.
