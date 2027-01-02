(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelParamsF2 — J2-M6 piece F, part 2: into level 0, and level 0 to level 0
      (pc-inflate,           ; env81)

    - [mt0_params_from_l19]: levels 1-9 -> 0 at deflateParams' boundary (RT), given the boundary facts;
    - [mt0_params_l0]: level 0 -> 0 (only the strategy moves);
    - [em_core_b0_params_from_b], [em_core_b0_params_l0]: the S5 side of both. *)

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
  Core.Bridge.DEmit.DStTripG Core.Bridge.DEmit.DStWin Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTailG
  Core.Bridge.DEmit.DStRt0 Core.Bridge.DEmit.DStored Core.Bridge.DEmit.DStoredIface Core.Bridge.DEmit.DStEm0
  Core.Bridge.DEmit.DStoredL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallB Core.Bridge.IRelCallD
  Core.Bridge.IRelCallHG Core.Bridge.IRelCallT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallH Core.Bridge.IRelCallR2
  Core.Bridge.IRelCallL0 Core.Bridge.IRelCallL0K Core.Bridge.IRelParams Core.Bridge.IRelParamsE
  Core.Bridge.IRelParamsF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** mt_inv at the idle view of a state whose configuration is [g] = the geometry at level [lv], from mt_inv of the
    state (any level): only the configuration changes, and the idle view resets the matcher. *)
(** mt_inv_g gw gm at the idle view of a state whose configuration is [g] = the geometry at level [lv], from mt_inv_g gw gm of the
    state (any level): only the configuration changes, and the idle view resets the matcher. *)
Lemma mt_idle_cfg_g : forall gw gm t lv sg, mt_inv_g gw gm t -> 0 <= lv <= 3 -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  (* B4: no pending match (the idle view drops it; the block field counts it) *)
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  mt_inv_g gw gm (rt_idle (RtDeflate14.setD_cfg (cf_geom_g (RtDeflate14.d_wrap t) lv gw gm sg) t)).
Proof.
  intros gw gm t lv sg H Hlv Hsg Hma0.
  pose proof ((mtg_cfg _ _) _ H) as Cfg.
  destruct H as [Geo Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ws, Md, Wz, Wm, Hm, Wp.
  constructor; idle_cbn; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg].
  - exact Geo.
  - rewrite cfg_level_g by lia. lia.
  - rewrite cfg_level_g, cfg_strategy_g by lia. reflexivity.
  - exact Wr.
  - exact Rb.
  - constructor; idle_cbn; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg].
    + unfold MsDefs.ms_chain_ok. idle_cbn. split.
      * intros i _. split; [unfold RtDeflate14.NIL; lia | left; reflexivity].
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
  - intros _. unfold RiskIface.ms_fast_inv. idle_cbn. unfold Chunk.MIN_MATCH. lia.
  - rewrite cfg_level_g by lia. intros E. lia.
  - exact Win.
  - left. reflexivity.
  - unfold Chunk.MIN_MATCH. lia.
  - exact Bs.
  - exact Hw.
  - destruct Slid as (slid & S0 & Sd & Sb & _ & _). exists slid.
    split; [exact S0|]. split; [exact Sd|]. split; [exact Sb|].
    split; intros E; unfold Chunk.MIN_MATCH in E; lia.
  - (* B4: the idle view keeps strstart, block_start, the window size and the symbols; no match was pending *)
    split; [| exact (proj2 Inl)].
    apply (blk_ok_ls t);
      [reflexivity | reflexivity | reflexivity | exact (eq_sym Hma0) | reflexivity | exact (proj1 Inl)].
  - intros E. unfold Chunk.MIN_MATCH in E. lia.
  - rewrite cfg_strategy_g. unfold cf_strat. exact Hsg.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_idle_cfg : forall t lv sg, mt_inv t -> 0 <= lv <= 3 -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  mt_inv (rt_idle (RtDeflate14.setD_cfg (cf_geom_s (RtDeflate14.d_wrap t) lv sg) t)).
Proof.
  intros t lv sg Hm Hlv Hsg Hma0. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_idle_cfg_g 15 8 t lv sg (mt_inv_to_g t Hm) Hlv Hsg Hma0) | exact (mt_wrap t Hm)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 1.  RT: levels 1-9 -> 0 at the boundary                                   *)
(* ------------------------------------------------------------------------- *)

Theorem mt0_params_from_l19_g : forall gw gm t sg,
  mt_inv_g gw gm t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> RtDeflate14.ls_strstart (RtDeflate14.d_ls t) =
    RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH -> RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <
    Chunk.MIN_MATCH ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t) = 0 -> RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Chunk.dg_w_size
    (RtDeflate14.d_cfg t) ->
  mt0_inv_g gw gm (PngModel.DeflateParams.params_set 0 sg t).
Proof.
  intros gw gm t sg H L Hsg Hla Hbs Hma Hml Hpl Hm0 Hins.
  rewrite ((params_l19_eq_g gw gm) t 0 sg H L ltac:(lia)).
  pose proof ((mt_idle_cfg_g gw gm) t 0 sg H ltac:(lia) Hsg Hma) as I0.
  pose proof ((mtg_cfg _ _) _ H) as Cfg.
  pose proof H as [Geo Lv Cf Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Stg].
  pose proof Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  rewrite Cfg in Ch, Hins.
  constructor; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_ls RtDeflate14.d_ts].
  - apply cfg_level_g. lia.
  - exact Hla.
  - exact I0.
  - unfold chain_m. cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_ls RtDeflate14.d_ts]. rewrite Hm0.
    split; [lia|]. split; [intros _; exact Ch | intros E; discriminate E].
  - lia.
  - exact Hins.
  - exact Hma.
  - lia.
  - lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem mt0_params_from_l19 : forall t sg,
  mt_inv t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> 0 <= sg <= PngModel.Trees.Z_FIXED ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> RtDeflate14.ls_strstart (RtDeflate14.d_ls t) =
    RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH -> RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) <
    Chunk.MIN_MATCH ->
  PngModel.Trees.ts_matches (RtDeflate14.d_ts t) = 0 -> RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Chunk.dg_w_size
    (RtDeflate14.d_cfg t) ->
  mt0_inv (PngModel.DeflateParams.params_set 0 sg t).
Proof.
  intros t sg Hm Hl Hsg Hla Hss Hma Hml Hpl Hmt Hins.
  apply mt0_inv_of_g;
    [exact (mt0_params_from_l19_g 15 8 t sg (mt_inv_to_g t Hm) Hl Hsg Hla Hss Hma Hml Hpl Hmt Hins)|].
  assert (Ew : RtDeflate14.d_wrap (PngModel.DeflateParams.params_set 0 sg t) = RtDeflate14.d_wrap t)
    by (unfold PngModel.DeflateParams.params_set; cbv zeta; repeat match goal with |- context [if ?c then _ else _] =>
      destruct c end;
        reflexivity).
  rewrite Ew. pose proof (mt_wrap t Hm). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT: level 0 -> 0 (only the strategy)                                  *)
(* ------------------------------------------------------------------------- *)

Theorem mt0_params_l0_g : forall gw gm t sg, mt0_inv_g gw gm t -> 0 <= sg <= PngModel.Trees.Z_FIXED -> mt0_inv_g gw gm
  (PngModel.DeflateParams.params_set 0 sg t).
Proof.
  intros gw gm t sg H0 Hsg.
  pose proof H0 as [L A I C B N Ma0 Ml0 Pl0].
  pose proof ((mtg_cfg _ _) _ I) as Cfg. change (RtDeflate14.d_cfg t = cf_geom_g (RtDeflate14.d_wrap t) (Chunk.dg_level
    (RtDeflate14.d_cfg t)) gw gm
                                           (Chunk.dg_strategy (RtDeflate14.d_cfg t))) in Cfg.
  assert (E : PngModel.DeflateParams.params_set 0 sg t = RtDeflate14.setD_cfg (cf_geom_g (RtDeflate14.d_wrap t) 0 gw gm
    sg) t).
  { unfold PngModel.DeflateParams.params_set. cbv zeta. rewrite L. cbn [negb Z.eqb].
    rewrite Cfg at 1. rewrite L. rewrite cfg_after_s_g by lia. reflexivity. }
  rewrite E.
  pose proof ((mt_idle_cfg_g gw gm) (rt_idle t) 0 sg I ltac:(lia) Hsg eq_refl) as I0.
  constructor; cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_ls RtDeflate14.d_ts].
  - apply cfg_level_g. lia.
  - exact A.
  - exact I0.
  - unfold chain_m in *. cbn [RtDeflate14.d_cfg RtDeflate14.setD_cfg RtDeflate14.d_ls RtDeflate14.d_ts]. rewrite Cfg in
    C. exact C.
  - exact B.
  - rewrite Cfg in N. exact N.
  - exact Ma0.
  - exact Ml0.
  - exact Pl0.
Qed.
(* Corollary of the general lemma above. *)
Theorem mt0_params_l0 : forall t sg, mt0_inv t -> 0 <= sg <= PngModel.Trees.Z_FIXED -> mt0_inv
  (PngModel.DeflateParams.params_set 0 sg t).
Proof.
  intros t sg Hm Hsg.
  apply mt0_inv_of_g; [exact (mt0_params_l0_g 15 8 t sg (mt0_inv_to_g t Hm) Hsg)|].
  assert (Ew : RtDeflate14.d_wrap (PngModel.DeflateParams.params_set 0 sg t) = RtDeflate14.d_wrap t)
    by (unfold PngModel.DeflateParams.params_set; cbv zeta; repeat match goal with |- context [if ?c then _ else _] =>
      destruct c end;
        reflexivity).
  rewrite Ew. pose proof (mt_wrap _ (m0_idle _ Hm)) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  S5: into level 0, and level 0 to level 0                              *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_cfg_any_g : forall s lv lv' sg, em_core_b_w s -> 1 <= lv' <= 9 -> 0 <= sg <= 4 ->
  em_core_b_w (ubsan_halts.Z.DeflateState.set_level (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv) sg) lv').
Proof.
  intros s lv lv' sg [[Hc Hn] Hq] Hlv Hsg.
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
Lemma em_core_b_cfg_any : forall s lv lv' sg, em_core_b s -> 1 <= lv' <= 9 -> 0 <= sg <= 4 ->
  em_core_b (ubsan_halts.Z.DeflateState.set_level (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv) sg) lv').
Proof.
  intros s lv lv' sg H Hlv Hsg.
  apply (em_core_b_of_w (ubsan_halts.Z.DeflateState.set_level (ubsan_halts.Z.DeflateState.set_strategy (s5_set_cfg s lv)
    sg) lv')).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ H)))) as L0.
    unfold s5_set_cfg. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b_cfg_any_g s lv lv' sg (em_core_b_to_w s H) Hlv Hsg).
Qed.

(** Levels 1-9 -> 0: em_core_b0 needs the queue's symbols gone ([sym_next = 0], the boundary). *)
(** Levels 1-9 -> 0: em_core_b0_w needs the queue's symbols gone ([sym_next = 0], the boundary). *)
Theorem em_core_b0_params_from_b_g : forall s sg, em_core_b_w s -> 0 <= sg <= 4 ->
  ubsan_halts.Z.DeflateState.ds_sym_next s = 0 ->
  em_core_b0_w (s5_params_set s 0 sg).
Proof.
  intros s sg Hb Hsg Hsn. pose proof (em_core_b_level_g s Hb) as L.
  destruct (em_core_b_facts_g s Hb) as (_ & _ & Hbv & _).
  unfold s5_params_set.
  replace (negb (ubsan_halts.Z.DeflateState.ds_level s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq;
    lia).
  rewrite dparams_set_level_eq.
  replace ((ubsan_halts.Z.DeflateState.ds_level s =? 0) && negb (ubsan_halts.Z.DeflateState.ds_matches s =? 0)) with
    false
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; lia).
  constructor.
  - unfold s5_set_cfg. destruct (ubsan_halts.Z.DeflateLz.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. reflexivity.
  - exact (em_core_b_cfg_any_g s 0 1 sg Hb ltac:(lia) Hsg).
  - unfold s5_set_cfg. destruct (ubsan_halts.Z.DeflateLz.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. exact Hsn.
  - unfold s5_set_cfg. destruct (ubsan_halts.Z.DeflateLz.configuration_table 0) as [[[g l] n] c]. cbv beta iota zeta.
    autorewrite with s5f_strategy s5f_level s5f_max_lazy_match s5f_good_match s5f_nice_match
      s5f_max_chain_length. exact Hbv.
Qed.
(* Corollary of the general lemma above. *)
Theorem em_core_b0_params_from_b : forall s sg, em_core_b s -> 0 <= sg <= 4 -> ubsan_halts.Z.DeflateState.ds_sym_next s
  = 0 ->
  em_core_b0 (s5_params_set s 0 sg).
Proof.
  intros s sg H Hsg Hsn.
  apply (em_core_b0_of_w (s5_params_set s 0 sg)).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ H)))) as L0.
    unfold s5_params_set, s5_set_cfg, DP_Model.dparams_set_level. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b0_params_from_b_g s sg (em_core_b_to_w s H) Hsg Hsn).
Qed.

Lemma set_level_strategy : forall s v w, ubsan_halts.Z.DeflateState.set_level (ubsan_halts.Z.DeflateState.set_strategy s
  w) v = ubsan_halts.Z.DeflateState.set_strategy (ubsan_halts.Z.DeflateState.set_level s v) w.
Proof. intros s v w. destruct s. reflexivity. Qed.

(** Level 0 -> 0: only the strategy. *)
(** Level 0 -> 0: only the strategy. *)
Theorem em_core_b0_params_l0_g : forall s sg, em_core_b0_w s -> 0 <= sg <= 4 -> em_core_b0_w (s5_params_set s 0 sg).
Proof.
  intros s sg [L0 C0 Sy0 Bv0] Hsg.
  unfold s5_params_set. rewrite L0. cbn [negb Z.eqb].
  constructor.
  - autorewrite with s5f_strategy. exact L0.
  - rewrite set_level_strategy. exact (em_core_b_strat_g _ sg C0 Hsg).
  - autorewrite with s5f_strategy. exact Sy0.
  - autorewrite with s5f_strategy. exact Bv0.
Qed.
(* Corollary of the general lemma above. *)
Theorem em_core_b0_params_l0 : forall s sg, em_core_b0 s -> 0 <= sg <= 4 -> em_core_b0 (s5_params_set s 0 sg).
Proof.
  intros s sg H Hsg.
  apply (em_core_b0_of_w (s5_params_set s 0 sg)).
  - pose proof (proj1 (ec_lbs _ (proj1 (eb_core _ (e0_core _ H))))) as L0.
    unfold s5_params_set, s5_set_cfg, DP_Model.dparams_set_level. cbv zeta.
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    | |- context [match ?x with pair _ _ => _ end] => destruct x as [[[? ?] ?] ?]
    end; exact L0.
  - exact (em_core_b0_params_l0_g s sg (em_core_b0_to_w s H) Hsg).
Qed.
