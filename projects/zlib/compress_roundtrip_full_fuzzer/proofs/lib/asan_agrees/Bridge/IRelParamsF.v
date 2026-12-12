(** * Bridge.IRelParamsF — J2-M6 piece F: rt_bi and em_core_bl across deflateParams' parameter change
      (pc-inflate,           ; env81: option A, wrap 1 or 2)

    The transfers behind [IRelParamsG]'s two hypotheses.  The RT facts deflateParams' boundary gives (lookahead 0,
    strstart = block_start, no pending literal or symbol, prevlen / matchlen below MIN_MATCH, insert <= w_size,
    matches = 0) are explicit premises here; rt_bi r4 / r5 / r6 supplies them (            's RtParams* files,
    bd_sym, rt_ins).
    Part 1: levels 1-9 to levels 1-9 (RT [mt_inv], S5 [em_core_b]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill1 MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG DStKit DStTrip DStWin DStTail DStored DStoredIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallCF IRelCallE IRelCallCH IRelCallCS IRelCallH IRelCallB IRelCallD IRelCallHG IRelCallT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallF
  asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0 asan_agrees.Bridge.IRelParams asan_agrees.Bridge.IRelParamsE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The configuration after params_set                                    *)
(* ------------------------------------------------------------------------- *)

Lemma zdefl_id : forall lv, 0 <= lv <= 9 -> RC.zdefl_level lv = lv.
Proof. intros lv H. unfold RC.zdefl_level. destruct (Z.eqb_spec lv (-1)); lia. Qed.

(** B1: the same four facts over cf_geom_g (any window bits and memory level). *)
Lemma cfg_after_g : forall wr k w m sg0 lv sg, 0 <= lv <= 9 ->
  RDP.dg_set_strategy sg (RDP.dg_set_level lv (cf_geom_g wr k w m sg0)) = cf_geom_g wr lv w m sg.
Proof.
  intros wr k w m sg0 lv sg H. unfold RDP.dg_set_strategy, RDP.dg_set_level, cf_geom_g, RC.defl_geom_wrap.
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
  RDP.dg_set_strategy sg (RDP.dg_set_level lv (cf_geom_s w k sg0)) = cf_geom_s w lv sg.
Proof.
  intros. first [ eapply cfg_after_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_after_g; via_g_close ].
Qed.

Lemma cfg_after_s_g : forall wr k w m sg0 sg, 0 <= k <= 9 ->
  RDP.dg_set_strategy sg (cf_geom_g wr k w m sg0) = cf_geom_g wr k w m sg.
Proof.
  intros wr k w m sg0 sg H. unfold RDP.dg_set_strategy, cf_geom_g, RC.defl_geom_wrap. cbv zeta. cbn. reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_after_s : forall w k sg0 sg, 0 <= k <= 9 ->
  RDP.dg_set_strategy sg (cf_geom_s w k sg0) = cf_geom_s w k sg.
Proof.
  intros. first [ eapply cfg_after_s_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_after_s_g; via_g_close ].
Qed.

Lemma cfg_level_g : forall wr lv w m sg, 0 <= lv <= 9 -> RC.dg_level (cf_geom_g wr lv w m sg) = lv.
Proof. intros wr lv w m sg H. unfold cf_geom_g, RC.defl_geom_wrap. cbn. exact (zdefl_id lv H). Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_level : forall w lv sg, 0 <= lv <= 9 -> RC.dg_level (cf_geom_s w lv sg) = lv.
Proof.
  intros. first [ eapply cfg_level_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_level_g; via_g_close ].
Qed.

Lemma cfg_strategy_g : forall wr lv w m sg, RC.dg_strategy (cf_geom_g wr lv w m sg) = sg.
Proof. intros. reflexivity. Qed.
(* Corollary of the general lemma above. *)
Lemma cfg_strategy : forall w lv sg, RC.dg_strategy (cf_geom_s w lv sg) = sg.
Proof.
  intros. first [ eapply cfg_strategy_g; via_g_close
    | apply s5_geom_of_g; eapply cfg_strategy_g; via_g_close ].
Qed.

(** At levels 1-9 params_set only moves the configuration. *)
(** At levels 1-9 params_set only moves the configuration. *)
Lemma params_l19_eq_g : forall gw gm t lv sg, mt_inv_g gw gm t -> 1 <= RC.dg_level (RD.d_cfg t) -> 0 <= lv <= 9 ->
  RDP.params_set lv sg t = RD.setD_cfg (cf_geom_g (RD.d_wrap t) lv gw gm sg) t.
Proof.
  intros gw gm t lv sg H L Hlv.
  pose proof ((mtg_cfg _ _) _ H) as Cfg. pose proof ((mtg_level _ _) _ H) as Lv.
  unfold RDP.params_set. cbv zeta.
  destruct (Z.eqb_spec (RC.dg_level (RD.d_cfg t)) lv) as [E|E]; cbn [negb].
  - rewrite Cfg at 1. rewrite cfg_after_s_g by lia. subst lv. reflexivity.
  - replace ((RC.dg_level (RD.d_cfg t) =? 0) && negb (RT.ts_matches (RD.d_ts t) =? 0)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
    cbn [RD.d_cfg RD.setD_cfg]. rewrite Cfg at 1. rewrite cfg_after_g by lia.
    destruct t; reflexivity.
Qed.
Lemma params_l19_eq : forall t lv sg, mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> 0 <= lv <= 9 ->
  RDP.params_set lv sg t = RD.setD_cfg (cf_geom_s (RD.d_wrap t) lv sg) t.
Proof.
  intros. first [ eapply (params_l19_eq_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (params_l19_eq_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT: mt_inv at levels 1-9 to levels 1-9                                *)
(* ------------------------------------------------------------------------- *)

Theorem mt_inv_params_l19_g : forall gw gm t lv sg,
  mt_inv_g gw gm t -> 1 <= RC.dg_level (RD.d_cfg t) -> 1 <= lv <= 9 -> 0 <= sg <= RT.Z_FIXED ->
  (lv <= 3 -> 4 <= RC.dg_level (RD.d_cfg t) ->
   RD.ls_matchlen (RD.d_ls t) < RC.MIN_MATCH /\ RD.ls_prevlen (RD.d_ls t) < RC.MIN_MATCH) ->
  mt_inv_g gw gm (RDP.params_set lv sg t).
Proof.
  intros gw gm t lv sg H L Hlv Hsg Hsf.
  rewrite ((params_l19_eq_g gw gm) t lv sg H L ltac:(lia)).
  pose proof ((mtg_cfg _ _) _ H) as Cfg.
  destruct H as [Geo Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ch, Ws, Md, Wm, Hm, Wp.
  constructor; cbn [RD.d_cfg RD.setD_cfg RD.d_wrap RD.d_ls RD.d_strm].
  - exact Geo.
  - rewrite cfg_level_g by lia. lia.
  - rewrite cfg_level_g, cfg_strategy_g by lia. reflexivity.
  - exact Wr.
  - exact Rb.
  - constructor; cbn [RD.d_cfg RD.setD_cfg RD.d_ls].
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
    destruct (Z_le_gt_dec (RC.dg_level (RD.d_cfg t)) 3) as [K|K].
    + exact (Fa K).
    + exact (Hsf Hf ltac:(lia)).
  - rewrite cfg_level_g by lia. intros Hs.
    destruct (Z_le_gt_dec 4 (RC.dg_level (RD.d_cfg t))) as [K|K].
    + pose proof (Sl K) as S. unfold RK.ms_slow_inv in *. rewrite Cfg in S. exact S.
    + destruct (Fa ltac:(lia)) as [F1 F2]. unfold RK.ms_slow_inv. cbn [RD.d_ls RD.d_cfg RD.setD_cfg].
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
  mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> 1 <= lv <= 9 -> 0 <= sg <= RT.Z_FIXED ->
  (lv <= 3 -> 4 <= RC.dg_level (RD.d_cfg t) ->
   RD.ls_matchlen (RD.d_ls t) < RC.MIN_MATCH /\ RD.ls_prevlen (RD.d_ls t) < RC.MIN_MATCH) ->
  mt_inv (RDP.params_set lv sg t).
Proof.
  intros t lv sg Hm Hl Hlv Hsg Hml.
  apply (proj2 (mt_inv_g_15_8 _)). split.
  - exact (mt_inv_params_l19_g 15 8 t lv sg (mt_inv_to_g t Hm) Hl Hlv Hsg Hml).
  - assert (Ew : RD.d_wrap (RDP.params_set lv sg t) = RD.d_wrap t)
      by (unfold RDP.params_set; cbv zeta; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
          reflexivity).
    rewrite Ew. exact (mt_wrap t Hm).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  S5: em_core_b across the parameter setters                            *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_cfg_g : forall s lv sg, em_core_b_w s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b_w (DS.set_strategy (s5_set_cfg s lv) sg).
Proof.
  intros s lv sg [[Hc Hn] Hq] Hlv Hsg.
  unfold s5_set_cfg. destruct (DL.configuration_table lv) as [[[g l] n] c]. cbv beta iota zeta.
  constructor.
  - split.
    + destruct Hc. constructor;
        autorewrite with s5f_pending s5f_pending_out s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match
          s5f_nice_match s5f_max_chain_length in *;
        first [ assumption | lia | match goal with Hx : _ |- _ => exact Hx end ].
    + exact Hn.
  - autorewrite with s5f_pending s5f_pending_out s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match
      s5f_nice_match s5f_max_chain_length in *. exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_cfg : forall s lv sg, em_core_b s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b (DS.set_strategy (s5_set_cfg s lv) sg).
Proof.
  intros s lv sg H Hlv Hsg.
  apply (em_core_b_of_w (DS.set_strategy (s5_set_cfg s lv) sg)).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ H)))) as L0.
    unfold s5_set_cfg. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b_cfg_g s lv sg (em_core_b_to_w s H) Hlv Hsg).
Qed.

Lemma em_core_b_strat_g : forall s sg, em_core_b_w s -> 0 <= sg <= 4 -> em_core_b_w (DS.set_strategy s sg).
Proof.
  intros s sg [[Hc Hn] Hq] Hsg. constructor.
  - split.
    + destruct Hc. constructor; autorewrite with s5f_pending s5f_pending_out s5f_strategy in *;
        first [ assumption | lia | match goal with Hx : _ |- _ => exact Hx end ].
    + exact Hn.
  - autorewrite with s5f_pending s5f_pending_out s5f_strategy in *. exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_strat : forall s sg, em_core_b s -> 0 <= sg <= 4 -> em_core_b (DS.set_strategy s sg).
Proof.
  intros s sg H Hsg.
  apply (em_core_b_of_w (DS.set_strategy s sg)); [exact (proj1 (ec_lbs _ (proj1 (eb_core _ H))))|].
  exact (em_core_b_strat_g s sg (em_core_b_to_w s H) Hsg).
Qed.

(** Levels 1-9 to levels 1-9: no hash change, only the level, its table numbers and the strategy. *)
(** Levels 1-9 to levels 1-9: no hash change, only the level, its table numbers and the strategy. *)
Theorem em_core_b_params_l19_g : forall s lv sg, em_core_b_w s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b_w (s5_params_set s lv sg).
Proof.
  intros s lv sg Hb Hlv Hsg. pose proof (em_core_b_level_g s Hb) as L.
  unfold s5_params_set.
  destruct (negb (DS.ds_level s =? lv)) eqn:E.
  - rewrite dparams_set_level_eq.
    replace ((DS.ds_level s =? 0) && negb (DS.ds_matches s =? 0)) with false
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
