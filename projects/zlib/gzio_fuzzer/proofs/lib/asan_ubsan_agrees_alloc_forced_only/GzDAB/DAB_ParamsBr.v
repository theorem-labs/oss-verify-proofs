(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 207 of its 242 lines of code are new or changed and 130 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_ParamsBr.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe RefDeflateRel
  RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4 DAB_ParStmt DAB_PathBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_DPath DAB_DCore DAB_AICore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** GzDA.Br_path's return-code lemmas, copied (Br_path cannot enter the ASan stage) *)
(** deflate's return code is Z_BUF_ERROR (-5), Z_STREAM_ERROR (-2), Z_OK (0) or Z_STREAM_END (1) *)
Local Ltac rc_leaf := cbn [snd err_return]; try unfold Z_OK; try unfold Z_STREAM_END; try unfold Z_BUF_ERROR;
  try unfold Z_STREAM_ERROR; lia.

Lemma rc_dc_fin : forall X flush, -5 <= snd (dc_fin X flush) <= 1.
Proof.
  intros X flush. unfold dc_fin.
  destruct (negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (ds_wrap X <=? 0); cbv iota; [rc_leaf|].
  rewrite deflate_trailer_eq. cbv zeta. destruct (negb (_ =? 0)); rc_leaf.
Qed.

Lemma rc_dc_blocks : forall X flush, -5 <= snd (dc_blocks X flush) <= 1.
Proof.
  intros X flush. unfold dc_blocks.
  assert (E : snd (deflate_blocks X flush) = None \/ snd (deflate_blocks X flush) = Some Z_OK).
  { rewrite (deflate_blocks_unfold4 flush X).
    destruct (blk_cond X flush); cbv iota; [|left; reflexivity].
    destruct (run_compress_func X flush) as [s b]. cbv iota zeta.
    destruct b; cbn [block_state_eqb orb]; cbv iota;
      repeat match goal with |- context [if ?c then _ else _] => destruct c; cbv iota end;
      cbn [snd]; first [left; reflexivity | right; reflexivity]. }
  destruct (deflate_blocks X flush) as [s r]. cbn [snd] in E.
  destruct E as [E|E]; subst r; cbv iota; [apply rc_dc_fin | rc_leaf].
Qed.

Lemma rc_dc_gz : forall X flush, -5 <= snd (dc_gz X flush) <= 1.
Proof.
  intros X flush. unfold dc_gz.
  destruct (ds_status X =? GZIP_STATE); cbv iota; [|apply rc_dc_blocks].
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_blocks].
Qed.

Lemma rc_dc_hdr : forall X flush, -5 <= snd (dc_hdr X flush) <= 1.
Proof.
  intros X flush. unfold dc_hdr.
  destruct (ds_status X =? INIT_STATE); cbv iota; [|apply rc_dc_gz].
  rewrite deflate_zlib_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_gz].
Qed.

Lemma rc_dc_body : forall X flush, -5 <= snd (dc_body X flush) <= 1.
Proof.
  intros X flush. unfold dc_body.
  destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)); cbv iota; [rc_leaf | apply rc_dc_hdr].
Qed.

Lemma rc_core : forall s flush, -5 <= snd (deflate_core s flush) <= 1.
Proof.
  intros s flush. rewrite deflate_core_eq.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); cbv iota; [rc_leaf|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (cs_avail_out (ds_strm s) =? 0); cbv iota; [rc_leaf|].
  unfold dc_pend. cbv zeta.
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)); cbv iota.
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); cbv iota; [rc_leaf | apply rc_dc_body].
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf | apply rc_dc_body].
Qed.

(** the state deflateParams sees: the persistent state with an input-free call stream of [ao] bytes of room *)
Definition dp_x0 (x : deflate_state) (ao : Z) : deflate_state :=
  DeflateState.set_strm x (cstrm_of_call (mkZCall [] ao (zstrm_of_cs (ds_strm x)))).

(** deflateParams at level -1 is deflateParams at level 6 *)
Lemma dp_core_level : forall s level strategy,
  deflateParams_core s level strategy = deflateParams_core s (dp_level level) strategy.
Proof.
  intros s level strategy. unfold dp_level.
  destruct (Z.eqb_spec level Z_DEFAULT_COMPRESSION) as [E|E]; [subst; apply deflateParams_core_dflt | reflexivity].
Qed.

(** the level change keeps the stream fields *)
Lemma strm_dp_set_level : forall X lv, ds_strm (dparams_set_level X lv) = ds_strm X.
Proof.
  intros X lv. unfold dparams_set_level. cbv zeta.
  destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; reflexivity.
Qed.

Lemma strm_dp_switch : forall X lv strategy,
  ds_strm (set_strategy (if negb (ds_level X =? lv) then dparams_set_level X lv else X) strategy) = ds_strm X.
Proof. intros X lv strategy. destruct (negb (ds_level X =? lv)); [apply strm_dp_set_level | reflexivity]. Qed.

(** the level change keeps the status *)
Lemma status_dp_set_level : forall X lv, ds_status (dparams_set_level X lv) = ds_status X.
Proof.
  intros X lv. unfold dparams_set_level. cbv zeta.
  destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; reflexivity.
Qed.

Lemma status_dp_switch : forall X lv strategy,
  ds_status (set_strategy (if negb (ds_level X =? lv) then dparams_set_level X lv else X) strategy) = ds_status X.
Proof. intros X lv strategy. destruct (negb (ds_level X =? lv)); [apply status_dp_set_level | reflexivity]. Qed.

(** the source's [dparams_lv_ok]: the level change's premises from the kit's invariant *)
Lemma dparams_lv_ok : forall level strategy X, dwf X -> DX X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  ds_lit_bufsize X = 16384 ->
  dparams_lvA level strategy (set_strategy (if negb (ds_level X =? level) then dparams_set_level X level else X) strategy, Z_OK) X.
Proof.
  intros level strategy X D XX WS HS LBS. unfold dparams_lvA.
  pose proof (df_level _ D) as RL. pose proof (dx_matches _ XX) as RM. pose proof (dx_nsym _ XX) as RN. rewrite LBS in RN.
  split; [exact RL|]. split; [lia|].
  split.
  - intros EL. rewrite EL, Z.eqb_refl. reflexivity.
  - intros NL. replace (ds_level X =? level) with false by (symmetry; apply Z.eqb_neq; exact NL). cbn [negb].
    split; [| reflexivity]. intros _ _. split; [exact WS|]. split; [exact HS|].
    split; intros i Hi; [apply (df_hb _ D); rewrite HS | apply (df_pb _ D); rewrite WS]; exact Hi.
Qed.

Section Params.
  Variables (x : deflate_state) (level strategy ao : Z).
  Hypothesis HINV : dinv x.
  Hypothesis HLV : - 2 ^ 31 <= level < 2 ^ 31.
  Hypothesis HSG : - 2 ^ 31 <= strategy < 2 ^ 31.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.

  Let zc := mkZCall [] ao (zstrm_of_cs (ds_strm x)).

  Lemma pb_HZC : dcall_wf zc.
  Proof.
    unfold dcall_wf. change (zc_strm zc) with (zstrm_of_cs (ds_strm x)). change (zc_avail_out zc) with ao.
    change (zc_input zc) with (@nil Z).
    split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 HINV)))))|].
    split; [lia|]. split; [exact eq_refl | constructor].
  Qed.
  Lemma pb_DD : DD (dp_x0 x ao). Proof. unfold dp_x0. apply DD_set_strm. exact (proj1 HINV). Qed.

  Lemma pb_IL : arr_len (cs_input (ds_strm (dp_x0 x ao))) = 0. Proof. exact (arr_len_of_list (@nil Z)). Qed.

  (** discharge the premises of a [DA_PathBr] call lemma [H] at [zc], in whatever order they come *)
  Local Ltac pb_args H :=
    repeat match type of H with
    | ?A -> _ =>
        let A' := fresh "A" in
        assert (A' : A) by first [ exact HINV | exact pb_HZC | (unfold Z_BLOCK; lia) | exact (proj2 HAO)
                                 | exact eq_refl ];
        specialize (H A'); clear A'
    end.

  (** [DA_PathBr]'s call lemmas at [zc], their state spelled [dp_x0 x ao] *)
  Lemma pb_path : defl_pathgA4 [] 5 (deflate_core (dp_x0 x ao) 5) (dp_x0 x ao).
  Proof. pose proof (DAB_DPath.dpath_A4 x zc 5) as H. pb_args H. exact H. Qed.
  Lemma pb_dinv : dinv (fst (deflate_core (dp_x0 x ao) 5))
    /\ dpost_ok dwf (dp_x0 x ao) (fst (deflate_core (dp_x0 x ao) 5)) (snd (deflate_core (dp_x0 x ao) 5)).
  Proof.
    pose proof (DAB_DCore.deflate_core_dinv x zc 5) as H. pb_args H. destruct H as (A & _ & C).
    split; [exact A | exact C].
  Qed.

  (** the call's stream facts, for any state whose stream is the call's result *)
  Lemma strm_ok_of : forall (s : deflate_state) (rc : Z),
    cs_next_in (ds_strm s) = 0 -> cs_avail_in (ds_strm s) = 0 ->
    Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s) = ao -> 0 <= cs_avail_out (ds_strm s) ->
    - 5 <= rc <= 1 ->
    cs_next_in (ds_strm s) = 0 /\ cs_avail_in (ds_strm s) = 0 /\ (length (cs_out_rev (ds_strm s)) <= Z.to_nat ao)%nat
    /\ cs_avail_out (ds_strm s) = ao - Z.of_nat (length (cs_out_rev (ds_strm s))) /\ - 2 ^ 31 <= rc < 2 ^ 31.
  Proof. intros s rc N A O P R. split; [exact N|]. split; [exact A|]. split; [lia|]. split; lia. Qed.

  (** DP_PATH: the path premise of [GzDP.DP_Stmt.deflateParams_in_stmtg4]; its flush case is
      [DA_PathBr.defl_pathg4_intro] at flush 5. *)
  Theorem dparams_path_intro :
    dparams_pathA4 [] level strategy (deflateParams_core (dp_x0 x ao) level strategy) (dp_x0 x ao).
  Proof.
    pose proof pb_DD as [D0 X0]. pose proof HINV as (_ & P & WS & HS & LBS & _).
    unfold dparams_pathA4.
    split; [right; exact (PATG4_st _ P)|].
    split; [exact (df_level _ D0)|].
    split; [pose proof (df_strategy _ D0) as R; unfold Z_FIXED in R; lia|].
    split; [exact (df_lf _ D0)|].
    split; [exact HLV|]. split; [exact HSG|].
    intros [HL HS4].
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4). cbv zeta.
    split.
    - intros Efl. rewrite Efl.
      pose proof pb_path as PATH. pose proof pb_dinv as DIN.
      pose proof (rc_core (dp_x0 x ao) 5) as RC. pose proof pb_IL as IL.
      change (deflate_core (dp_x0 x ao) 5) with (deflate_core (dp_x0 x ao) Z_BLOCK) in *.
      revert DIN PATH RC. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd].
      intros (DI1 & DP1) PATH RC.
      destruct DI1 as ((D1 & XX1) & _ & WS1 & HS1 & LBS1 & _).
      destruct DP1 as (_ & DK1 & _ & NI1 & NA1 & _).
      pose proof (ok_ain _ DK1) as AI1. rewrite IL in NI1, NA1.
      pose proof (df_strstart _ D1) as RSS. pose proof (df_look _ D1) as RLA. pose proof (df_sl _ D1) as RSL.
      rewrite WS1 in RSL. pose proof (dx_nsym _ XX1) as RN. rewrite LBS1 in RN. pose proof (dx_ma _ XX1) as RMA.
      assert (RBS : - 2^62 <= ds_block_start s1 < 2^62).
      { destruct (Z.eq_dec (dmode s1) 0) as [M|M].
        - pose proof (dx_st0 _ XX1 M) as (_ & B & _). lia.
        - pose proof (dx_ext _ XX1 M) as B. lia. }
      split; [exact PATH|]. split; [lia|]. split; [exact RSS|]. split; [lia|]. split; [exact RBS|].
      split.
      { destruct (err =? Z_STREAM_ERROR); [cbn [fst]; apply Nat.le_refl|].
        destruct (_ || _); cbn [fst]; [apply Nat.le_refl|].
        rewrite strm_dp_switch. apply Nat.le_refl. }
      split; [exact RC|].
      split; [intros E; rewrite E; reflexivity|].
      split.
      { intros NE HOR. replace (err =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact NE).
        destruct HOR as [A|A].
        - replace (cs_avail_in (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity.
        - replace (ds_strstart s1 - ds_block_start s1 + ds_lookahead s1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A).
          rewrite orb_true_r. reflexivity. }
      intros NE A0 S0. replace (err =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact NE).
      rewrite A0, S0. cbn [Z.eqb negb orb].
      exact (dparams_lv_ok (dp_level level) strategy s1 D1 XX1 WS1 HS1 LBS1).
    - intros Efl. rewrite Efl.
      apply (dparams_lv_ok (dp_level level) strategy (dp_x0 x ao) D0 X0); [exact WS| exact HS| exact LBS].
  Qed.

  (** DP_STRM: the call's stream after deflateParams: no input read, the output within [ao], the return code an
      int. *)
  Theorem dparams_strm :
    let r := deflateParams_core (dp_x0 x ao) level strategy in
    let c1 := ds_strm (fst r) in
    cs_next_in c1 = 0 /\ cs_avail_in c1 = 0 /\ (length (cs_out_rev c1) <= Z.to_nat ao)%nat
    /\ cs_avail_out c1 = ao - Z.of_nat (length (cs_out_rev c1)) /\ - 2 ^ 31 <= snd r < 2 ^ 31.
  Proof.
    pose proof pb_DD as [D0 X0]. pose proof pb_IL as IL. cbv zeta.
    assert (S0 : forall rc, - 5 <= rc <= 1 ->
              cs_next_in (ds_strm (dp_x0 x ao)) = 0 /\ cs_avail_in (ds_strm (dp_x0 x ao)) = 0
              /\ (length (cs_out_rev (ds_strm (dp_x0 x ao))) <= Z.to_nat ao)%nat
              /\ cs_avail_out (ds_strm (dp_x0 x ao)) = ao - Z.of_nat (length (cs_out_rev (ds_strm (dp_x0 x ao))))
              /\ - 2 ^ 31 <= rc < 2 ^ 31).
    { intros rc R. apply strm_ok_of; [reflexivity | reflexivity | cbn; lia | cbn; lia | exact R]. }
    destruct (dp_valid_dec level strategy) as [[HL HS4]|HV].
    2:{ rewrite (deflateParams_core_bad _ level strategy (df_status _ D0) HV). cbn [fst snd].
        apply S0. unfold Z_STREAM_ERROR. lia. }
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4). cbv zeta.
    destruct (dparams_flushes (dp_x0 x ao) (dp_level level) strategy).
    - pose proof pb_dinv as DIN.
      pose proof (rc_core (dp_x0 x ao) 5) as RC.
      change (deflate_core (dp_x0 x ao) 5) with (deflate_core (dp_x0 x ao) Z_BLOCK) in *.
      revert DIN RC. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd].
      intros (_ & DP1) RC.
      destruct DP1 as (_ & DK1 & _ & NI1 & NA1 & OA1 & AO1 & _).
      pose proof (ok_ain _ DK1) as AI1. rewrite IL in NI1, NA1.
      change (Z.of_nat (length (cs_out_rev (ds_strm (dp_x0 x ao)))) + cs_avail_out (ds_strm (dp_x0 x ao))) with (0 + ao) in OA1.
      assert (F1 : forall rc, - 5 <= rc <= 1 ->
                cs_next_in (ds_strm s1) = 0 /\ cs_avail_in (ds_strm s1) = 0 /\ (length (cs_out_rev (ds_strm s1)) <= Z.to_nat ao)%nat
                /\ cs_avail_out (ds_strm s1) = ao - Z.of_nat (length (cs_out_rev (ds_strm s1))) /\ - 2 ^ 31 <= rc < 2 ^ 31).
      { intros rc R. apply strm_ok_of; [lia | lia | lia | exact AO1 | exact R]. }
      destruct (err =? Z_STREAM_ERROR); cbn [fst snd]; [exact (F1 err RC)|].
      destruct (_ || _); cbn [fst snd]; [apply F1; unfold Z_BUF_ERROR; lia|].
      rewrite strm_dp_switch. apply F1. unfold Z_OK. lia.
    - cbn [fst snd]. rewrite strm_dp_switch. apply S0. unfold Z_OK. lia.
  Qed.

  (** (v), the zrd flag: deflateParams keeps a stream unfinished: its deflate(Z_BLOCK) is
      [DA_PathBr.deflate_core_live]'s case, and the level and strategy change keeps the status. *)
  Theorem dparams_live : ds_status x <> FINISH_STATE ->
    ds_status (fst (deflateParams_core (dp_x0 x ao) level strategy)) <> FINISH_STATE.
  Proof.
    intros NF. pose proof pb_DD as [D0 X0].
    destruct (dp_valid_dec level strategy) as [[HL HS4]|HV].
    2:{ rewrite (deflateParams_core_bad _ level strategy (df_status _ D0) HV). cbn [fst]. exact NF. }
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4). cbv zeta.
    destruct (dparams_flushes (dp_x0 x ao) (dp_level level) strategy).
    - assert (LV : ds_status (fst (deflate_core (dp_x0 x ao) Z_BLOCK)) <> FINISH_STATE).
      { pose proof (DAB_AICore.ai_live x zc 5) as H. pb_args H. exact (H ltac:(unfold Z_FINISH; lia)). }
      revert LV. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd]. intros LV.
      destruct (err =? Z_STREAM_ERROR); cbn [fst]; [exact LV|].
      destruct (_ || _); cbn [fst]; [exact LV|].
      rewrite status_dp_switch. exact LV.
    - cbn [fst]. rewrite status_dp_switch. exact NF.
  Qed.
End Params.
