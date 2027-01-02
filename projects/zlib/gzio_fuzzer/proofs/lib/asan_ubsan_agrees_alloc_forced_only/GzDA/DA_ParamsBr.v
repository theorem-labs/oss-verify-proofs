(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 151 of its 188 lines of code are new or changed and 128 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/DA_ParamsBr.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe RefDeflateRel
  RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Stmt Br_path DA_PathBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model DP_Stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DA_ParamsBr () := KReplay.lz_vm "##<RI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tWp9!tW&LzCconfiguration_table!tX,4Init9Datatypes4prod!tx/!sF$5Logic2eq00!vM~5cstrm!v#s!t107ds_strm!t1~Dset_max_chain_length!t>~>set_nice_matc!t8~!t8%good!t8~!t8%B!vb'lazy!t<~!t<%9set_level!{}=bool00C!sF<andbC56Stdlib6ZArith6BinInt1Z3eqb!u6~8ds!u5%K!#3f>1!u3=neg!tn~e:ds!x2%es!t4~;!yJ%!t5$!v#@2!sD=8positive03!#74z:slide_hash!t1|clear!t1$K!#7n:1!tKo4GzDP8DP_ModelAdparams_!|e+".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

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
  ltac2:(KReplay.run1z (kr_t_DA_ParamsBr ()) [] "##<yp%1p'2g0000S10g001[S11g0029S12f0O1g003eS13Q!s%&1Q11O2S14!s-&5!s-$!sA$5Q!sa$4ES16g004_S17g006BS18!sG+Q10f0!s4$4!s4&1!s~+!s4$g007eS19g009US1:g00;?S1;g00<iS1<g00>WS1=g00@<S1>Q!u-$@\S1?g00A:S1@g00AWS1Af9!u6$C;S1BO2g00CYS1CQ!sG$D7S1Df9O1Q1BO2O1!sF$E]S1EQ!sz$Q1@Q!sG%g00GDS1Fg00GbS1G!sR&HGS1H!sF&IjS1If9O1n010!s#$20000!t%$f9!s;1f8O2f0O2f1O2f2O2f4O2i202p0i214goodi224lazyn20011!s[$120121122i231pi244nice!sG&3!sG'0124i251xi265chain!sH&5!sH$1123126O1Q18f3O1O3f0!w[$!wS+1Q16Q17Q!wv&!wh:Q19Q1:Q1;Q1<Q1=!vN'?!vQ$Af;!vr&Q!w1$Q1D!s8+O!y@$!w#1!sB$FQ!vu%Q1H!s7%If;!vk9;!vk2:!vk5!vU7!vH7!u~%7O1O3i271zpB1127f0!un$!uf+!v45!u~'2!u~B=!u~4=!u~>=!u~3!s7$If=!u~9=!u~2<!u~-3!v&%!u~7!uj%;O1O3!ue%!uk,!ue/!u9'>!u94>!u90>!s%$!v;+!v,6f0!u_3@!u_3!s7$If@!u_9@!u_2?!xS%f5!u_,!uK%@!{7'!t4$?!t41!twAE!tz,HfA!t]%A!t]:!tI&6!tU&3!tM'A!tM%g00KMS1J!t8%!tc$2S1KQ1Ki281bn01128!sy'pB2128Q!sT+?O1O2!sI7i291cpB0129i2:1n!s1$:i2;1l!s1$;i2<1g!s1$<f1f0!xk+301!xh%7!xZ$0123!sF93!sFH2123!{s1!#7y%Q!#8{$!#3<]7!z%47!|<>7!y[3!s7$If7!w|97!y[26!#3<\!#6P<1O1O3e!v=+g00Kg!vk%!sF/i2=2lv!w1$=i2>1X!s1$>o").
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
  dparams_lv level strategy (set_strategy (if negb (ds_level X =? level) then dparams_set_level X level else X) strategy, Z_OK) X.
Proof.
  intros level strategy X D XX WS HS LBS. unfold dparams_lv.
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
  Lemma pb_path : defl_pathg4 [] 5 (deflate_core (dp_x0 x ao) 5) (dp_x0 x ao).
  Proof. pose proof (defl_pathg4_intro x zc 5) as H. pb_args H. exact H. Qed.
  Lemma pb_dinv : dinv (fst (deflate_core (dp_x0 x ao) 5))
    /\ dpost_ok dwf (dp_x0 x ao) (fst (deflate_core (dp_x0 x ao) 5)) (snd (deflate_core (dp_x0 x ao) 5)).
  Proof.
    pose proof (deflate_core_dinv x zc 5) as H. pb_args H. destruct H as (A & _ & C).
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
    dparams_path4 [] level strategy (deflateParams_core (dp_x0 x ao) level strategy) (dp_x0 x ao).
  Proof.
    pose proof pb_DD as [D0 X0]. pose proof HINV as (_ & P & WS & HS & LBS & _).
    unfold dparams_path4.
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
      { pose proof (deflate_core_live x zc 5) as H. pb_args H. exact (H ltac:(unfold Z_FINISH; lia)). }
      revert LV. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd]. intros LV.
      destruct (err =? Z_STREAM_ERROR); cbn [fst]; [exact LV|].
      destruct (_ || _); cbn [fst]; [exact LV|].
      rewrite status_dp_switch. exact LV.
    - cbn [fst]. rewrite status_dp_switch. exact NF.
  Qed.
End Params.
