(** * Bridge.IRelParamsF — J2-M6 piece F: rt_bi and em_core_bl across deflateParams' parameter change
      (pc-inflate, 2026-11-03; env81: option A, wrap 1 or 2)

    The transfers behind [IRelParamsG]'s two hypotheses.  The RT facts deflateParams' boundary gives (lookahead 0,
    strstart = block_start, no pending literal or symbol, prevlen / matchlen below MIN_MATCH, insert <= w_size,
    matches = 0) are explicit premises here; rt_bi r4 / r5 / r6 supplies them (            's RtParams* files,
    bd_sym, rt_ins).
    Part 1: levels 1-9 to levels 1-9 (RT [mt_inv], S5 [em_core_b]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields IRelCall IRelCallF
  IRelCallR2 IRelCallL0 IRelParams IRelParamsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The configuration after params_set                                    *)
(* ------------------------------------------------------------------------- *)

Lemma zdefl_id : forall lv, 0 <= lv <= 9 -> RC.zdefl_level lv = lv.
Proof. intros lv H. unfold RC.zdefl_level. destruct (Z.eqb_spec lv (-1)); lia. Qed.

Lemma cfg_after : forall w k sg0 lv sg, 0 <= lv <= 9 ->
  RDP.dg_set_strategy sg (RDP.dg_set_level lv (cf_geom_s w k sg0)) = cf_geom_s w lv sg.
Proof.
  intros w k sg0 lv sg H. unfold RDP.dg_set_strategy, RDP.dg_set_level, cf_geom_s, RC.defl_geom_wrap.
  cbv zeta. cbn. rewrite (zdefl_id lv H). reflexivity.
Qed.

Lemma cfg_after_s : forall w k sg0 sg, 0 <= k <= 9 ->
  RDP.dg_set_strategy sg (cf_geom_s w k sg0) = cf_geom_s w k sg.
Proof.
  intros w k sg0 sg H. unfold RDP.dg_set_strategy, cf_geom_s, RC.defl_geom_wrap. cbv zeta. cbn. reflexivity.
Qed.

Lemma cfg_level : forall w lv sg, 0 <= lv <= 9 -> RC.dg_level (cf_geom_s w lv sg) = lv.
Proof. intros w lv sg H. unfold cf_geom_s, RC.defl_geom_wrap. cbn. exact (zdefl_id lv H). Qed.

Lemma cfg_strategy : forall w lv sg, RC.dg_strategy (cf_geom_s w lv sg) = sg.
Proof. intros. reflexivity. Qed.

(** At levels 1-9 params_set only moves the configuration. *)
Lemma params_l19_eq : forall t lv sg, mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> 0 <= lv <= 9 ->
  RDP.params_set lv sg t = RD.setD_cfg (cf_geom_s (RD.d_wrap t) lv sg) t.
Proof.
  intros t lv sg H L Hlv.
  pose proof (mt_cfg _ H) as Cfg. pose proof (mt_level _ H) as Lv.
  unfold RDP.params_set. cbv zeta.
  destruct (Z.eqb_spec (RC.dg_level (RD.d_cfg t)) lv) as [E|E]; cbn [negb].
  - rewrite Cfg at 1. rewrite cfg_after_s by lia. subst lv. reflexivity.
  - replace ((RC.dg_level (RD.d_cfg t) =? 0) && negb (RT.ts_matches (RD.d_ts t) =? 0)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
    cbn [RD.d_cfg RD.setD_cfg]. rewrite Cfg at 1. rewrite cfg_after by lia.
    destruct t; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT: mt_inv at levels 1-9 to levels 1-9                                *)
(* ------------------------------------------------------------------------- *)

Theorem mt_inv_params_l19 : forall t lv sg,
  mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> 1 <= lv <= 9 -> 0 <= sg <= RT.Z_FIXED ->
  (lv <= 3 -> 4 <= RC.dg_level (RD.d_cfg t) ->
   RD.ls_matchlen (RD.d_ls t) < RC.MIN_MATCH /\ RD.ls_prevlen (RD.d_ls t) < RC.MIN_MATCH) ->
  mt_inv (RDP.params_set lv sg t).
Proof.
  intros t lv sg H L Hlv Hsg Hsf.
  rewrite (params_l19_eq t lv sg H L ltac:(lia)).
  pose proof (mt_cfg _ H) as Cfg.
  destruct H as [Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ch, Ws, Md, Wm, Hm, Wp.
  constructor; cbn [RD.d_cfg RD.setD_cfg RD.d_wrap RD.d_ls RD.d_strm].
  - rewrite cfg_level by lia. lia.
  - rewrite cfg_level, cfg_strategy by lia. reflexivity.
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
  - rewrite cfg_level by lia. intros Hf.
    destruct (Z_le_gt_dec (RC.dg_level (RD.d_cfg t)) 3) as [K|K].
    + exact (Fa K).
    + exact (Hsf Hf ltac:(lia)).
  - rewrite cfg_level by lia. intros Hs.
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
  - rewrite cfg_strategy. unfold cf_strat. exact Hsg.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  S5: em_core_b across the parameter setters                            *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_cfg : forall s lv sg, em_core_b s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b (DS.set_strategy (s5_set_cfg s lv) sg).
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

Lemma em_core_b_strat : forall s sg, em_core_b s -> 0 <= sg <= 4 -> em_core_b (DS.set_strategy s sg).
Proof.
  intros s sg [[Hc Hn] Hq] Hsg. constructor.
  - split.
    + destruct Hc. constructor; autorewrite with s5f_pending s5f_pending_out s5f_strategy in *;
        first [ assumption | lia | match goal with Hx : _ |- _ => exact Hx end ].
    + exact Hn.
  - autorewrite with s5f_pending s5f_pending_out s5f_strategy in *. exact Hq.
Qed.

(** Levels 1-9 to levels 1-9: no hash change, only the level, its table numbers and the strategy. *)
Theorem em_core_b_params_l19 : forall s lv sg, em_core_b s -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  em_core_b (s5_params_set s lv sg).
Proof.
  intros s lv sg Hb Hlv Hsg. pose proof (em_core_b_level s Hb) as L.
  unfold s5_params_set.
  destruct (negb (DS.ds_level s =? lv)) eqn:E.
  - rewrite dparams_set_level_eq.
    replace ((DS.ds_level s =? 0) && negb (DS.ds_matches s =? 0)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
    exact (em_core_b_cfg s lv sg Hb Hlv Hsg).
  - exact (em_core_b_strat s sg Hb Hsg).
Qed.
