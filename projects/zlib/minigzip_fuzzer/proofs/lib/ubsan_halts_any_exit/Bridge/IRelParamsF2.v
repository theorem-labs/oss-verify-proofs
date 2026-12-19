(** * Bridge.IRelParamsF2 — J2-M6 piece F, part 2: into level 0, and level 0 to level 0
      (pc-inflate, 2026-11-03; env81)

    - [mt0_params_from_l19]: levels 1-9 -> 0 at deflateParams' boundary (RT), given the boundary facts;
    - [mt0_params_l0]: level 0 -> 0 (only the strategy moves);
    - [em_core_b0_params_from_b], [em_core_b0_params_l0]: the S5 side of both. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields IRelCall IRelCallF
  IRelCallH IRelCallR2 IRelCallL0 IRelCallL0K IRelParams IRelParamsE IRelParamsF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** mt_inv at the idle view of a state whose configuration is [g] = the geometry at level [lv], from mt_inv of the
    state (any level): only the configuration changes, and the idle view resets the matcher. *)
Lemma mt_idle_cfg : forall t lv sg, mt_inv t -> 0 <= lv <= 3 -> 0 <= sg <= RT.Z_FIXED ->
  mt_inv (rt_idle (RD.setD_cfg (cf_geom_s (RD.d_wrap t) lv sg) t)).
Proof.
  intros t lv sg H Hlv Hsg.
  pose proof (mt_cfg _ H) as Cfg.
  destruct H as [Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ws, Md, Wz, Wm, Hm, Wp.
  constructor; idle_cbn; cbn [RD.d_cfg RD.setD_cfg].
  - rewrite cfg_level by lia. lia.
  - rewrite cfg_level, cfg_strategy by lia. reflexivity.
  - exact Wr.
  - exact Rb.
  - constructor; idle_cbn; cbn [RD.d_cfg RD.setD_cfg].
    + unfold RMs.ms_chain_ok. idle_cbn. split.
      * intros i _. split; [unfold RD.NIL; lia | left; reflexivity].
      * exists (fun _ => False). split; [intros i _; left; reflexivity | intros q []].
    + exact Ws.
    + exact Md.
    + exact Wz.
    + exact Str.
    + exact Lk.
    + exact Rm.
    + exact Ins.
    + exact Wm.
    + exact Hm.
    + exact Wp.
  - intros _. unfold RK.ms_fast_inv. idle_cbn. unfold RC.MIN_MATCH. lia.
  - rewrite cfg_level by lia. intros E. lia.
  - exact Win.
  - left. reflexivity.
  - unfold RC.MIN_MATCH. lia.
  - exact Bs.
  - exact Hw.
  - destruct Slid as (slid & S0 & Sd & Sb & _ & _). exists slid.
    split; [exact S0|]. split; [exact Sd|]. split; [exact Sb|].
    split; intros E; unfold RC.MIN_MATCH in E; lia.
  - exact Inl.
  - intros E. unfold RC.MIN_MATCH in E. lia.
  - rewrite cfg_strategy. unfold cf_strat. exact Hsg.
Qed.

(* ------------------------------------------------------------------------- *)
(* 1.  RT: levels 1-9 -> 0 at the boundary                                   *)
(* ------------------------------------------------------------------------- *)

Theorem mt0_params_from_l19 : forall t sg,
  mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> 0 <= sg <= RT.Z_FIXED ->
  RD.ls_lookahead (RD.d_ls t) = 0 -> RD.ls_strstart (RD.d_ls t) = RD.ls_blockstart (RD.d_ls t) ->
  RD.ls_matchavail (RD.d_ls t) = 0 ->
  RD.ls_matchlen (RD.d_ls t) < RC.MIN_MATCH -> RD.ls_prevlen (RD.d_ls t) < RC.MIN_MATCH ->
  RT.ts_matches (RD.d_ts t) = 0 -> RD.ls_insert (RD.d_ls t) <= RC.dg_w_size (RD.d_cfg t) ->
  mt0_inv (RDP.params_set 0 sg t).
Proof.
  intros t sg H L Hsg Hla Hbs Hma Hml Hpl Hm0 Hins.
  rewrite (params_l19_eq t 0 sg H L ltac:(lia)).
  pose proof (mt_idle_cfg t 0 sg H ltac:(lia) Hsg) as I0.
  pose proof (mt_cfg _ H) as Cfg.
  pose proof H as [Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  pose proof Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ch, Hins.
  constructor; cbn [RD.d_cfg RD.setD_cfg RD.d_ls RD.d_ts].
  - apply cfg_level. lia.
  - exact Hla.
  - exact I0.
  - unfold chain_m. cbn [RD.d_cfg RD.setD_cfg RD.d_ls RD.d_ts]. rewrite Hm0.
    split; [lia|]. split; [intros _; exact Ch | intros E; discriminate E].
  - lia.
  - exact Hins.
  - exact Hma.
  - lia.
  - lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT: level 0 -> 0 (only the strategy)                                  *)
(* ------------------------------------------------------------------------- *)

Theorem mt0_params_l0 : forall t sg, mt0_inv t -> 0 <= sg <= RT.Z_FIXED -> mt0_inv (RDP.params_set 0 sg t).
Proof.
  intros t sg H0 Hsg.
  pose proof H0 as [L A I C B N Ma0 Ml0 Pl0].
  pose proof (mt_cfg _ I) as Cfg. change (RD.d_cfg t = cf_geom_s (RD.d_wrap t) (RC.dg_level (RD.d_cfg t))
                                           (RC.dg_strategy (RD.d_cfg t))) in Cfg.
  assert (E : RDP.params_set 0 sg t = RD.setD_cfg (cf_geom_s (RD.d_wrap t) 0 sg) t).
  { unfold RDP.params_set. cbv zeta. rewrite L. cbn [negb Z.eqb].
    rewrite Cfg at 1. rewrite L. rewrite cfg_after_s by lia. reflexivity. }
  rewrite E.
  pose proof (mt_idle_cfg (rt_idle t) 0 sg I ltac:(lia) Hsg) as I0.
  constructor; cbn [RD.d_cfg RD.setD_cfg RD.d_ls RD.d_ts].
  - apply cfg_level. lia.
  - exact A.
  - exact I0.
  - unfold chain_m in *. cbn [RD.d_cfg RD.setD_cfg RD.d_ls RD.d_ts]. rewrite Cfg in C. exact C.
  - exact B.
  - rewrite Cfg in N. exact N.
  - exact Ma0.
  - exact Ml0.
  - exact Pl0.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  S5: into level 0, and level 0 to level 0                              *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_cfg_any : forall s lv lv' sg, em_core_b s -> 1 <= lv' <= 9 -> 0 <= sg <= 4 ->
  em_core_b (DS.set_level (DS.set_strategy (s5_set_cfg s lv) sg) lv').
Proof.
  intros s lv lv' sg [[Hc Hn] Hq] Hlv Hsg.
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

(** Levels 1-9 -> 0: em_core_b0 needs the queue's symbols gone ([sym_next = 0], the boundary). *)
Theorem em_core_b0_params_from_b : forall s sg, em_core_b s -> 0 <= sg <= 4 -> DS.ds_sym_next s = 0 ->
  em_core_b0 (s5_params_set s 0 sg).
Proof.
  intros s sg Hb Hsg Hsn. pose proof (em_core_b_level s Hb) as L.
  destruct (em_core_b_facts s Hb) as (_ & _ & Hbv & _).
  unfold s5_params_set.
  replace (negb (DS.ds_level s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  rewrite dparams_set_level_eq.
  replace ((DS.ds_level s =? 0) && negb (DS.ds_matches s =? 0)) with false
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
  constructor.
  - unfold s5_set_cfg. destruct (DL.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. reflexivity.
  - exact (em_core_b_cfg_any s 0 1 sg Hb ltac:(lia) Hsg).
  - unfold s5_set_cfg. destruct (DL.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. exact Hsn.
  - unfold s5_set_cfg. destruct (DL.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. exact Hbv.
Qed.

Lemma set_level_strategy : forall s v w, DS.set_level (DS.set_strategy s w) v = DS.set_strategy (DS.set_level s v) w.
Proof. intros s v w. destruct s. reflexivity. Qed.

(** Level 0 -> 0: only the strategy. *)
Theorem em_core_b0_params_l0 : forall s sg, em_core_b0 s -> 0 <= sg <= 4 -> em_core_b0 (s5_params_set s 0 sg).
Proof.
  intros s sg [L0 C0 Sy0 Bv0] Hsg.
  unfold s5_params_set. rewrite L0. cbn [negb Z.eqb].
  constructor.
  - autorewrite with s5f_strategy. exact L0.
  - rewrite set_level_strategy. exact (em_core_b_strat _ sg C0 Hsg).
  - autorewrite with s5f_strategy. exact Sy0.
  - autorewrite with s5f_strategy. exact Bv0.
Qed.
