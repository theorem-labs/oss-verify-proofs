(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsPl — F2 of RtParamsFacts: [rt_pl] across deflate and deflateParams (            ,           ;
                         )

    [rt_pl t] = in deflate_slow, [MIN_MATCH <= prevlen -> prevlen < matchlen] ([SPl]); elsewhere [prevlen < 3].
    - Every deflate_slow trip ends in [SPl], whatever it started from: a trip that emits counts prev_length down to 0
      (ds_insert); a trip that does not sets prevlen := the old matchlen and takes the branch only when
      [~ (MIN_MATCH <= prevlen /\ matchlen <= prevlen)] ([sp_ds_body]).
    - deflate_fast, deflate_huff, deflate_rle and deflate_stored never write prev_length ([pl_*]).
    - The rest of deflate (headers, flush markers, trailer, flush_pending) keeps prevlen and matchlen ([pm_deflate]).
    - [params_pl]: deflateParams keeps [rt_pl], given [matchlen < 3] when it leaves deflate_slow (at a block boundary,
      MatchCand with matchavail = 0, or the bridge's ms_slow_inv).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.RtParamsFacts Core.RtParamsPlW.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 4. dispatch                                                              *)
(* ========================================================================== *)

Lemma dispatch_slow : forall flush s, uses_slow (d_cfg s) -> dispatch flush s = deflate_slow flush s.
Proof.
  intros flush s (L & H2 & H3 & Fs). unfold dispatch. cbv zeta.
  replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; exact L).
  replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact H2).
  replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact H3).
  rewrite Fs. reflexivity.
Qed.

Lemma pl_dispatch_other : forall flush s, ~ uses_slow (d_cfg s) ->
  ls_prevlen (d_ls (snd (dispatch flush s))) = ls_prevlen (d_ls s).
Proof.
  intros flush s Hn. unfold dispatch. cbv zeta.
  destruct (Z.eqb_spec (dg_level (d_cfg s)) 0) as [L|L]; [apply pl_stored|].
  destruct (Z.eqb_spec (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) as [H2|H2]; [apply pl_huff|].
  destruct (Z.eqb_spec (dg_strategy (d_cfg s)) Z_RLE) as [H3|H3]; [apply pl_rle|].
  destruct (cfg_func (dg_level (d_cfg s))) eqn:Ef; [apply pl_stored | apply pl_fast|].
  exfalso. apply Hn. split; [exact L|]. split; [exact H2|]. split; [exact H3|]. exact Ef.
Qed.

(* ========================================================================== *)
(** ** 5. The rest of deflate keeps prevlen and matchlen                       *)
(* ========================================================================== *)

Definition PMeq (a b : DSt) : Prop :=
  ls_prevlen (d_ls a) = ls_prevlen (d_ls b) /\ ls_matchlen (d_ls a) = ls_matchlen (d_ls b).

Lemma pm_trailer : forall s c s', deflate_trailer s = DfRet c s' -> PMeq s' s.
Proof.
  intros s c s' E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-. unfold PMeq.
  destruct (Z.ltb 0 _); rp_red; rewrite ls_fp; split; reflexivity.
Qed.

Lemma pm_run : forall flush s c s', deflate_run flush s = DfRet c s' ->
  PMeq s' s \/ PMeq s' (snd (dispatch flush s)).
Proof.
  intros flush s c s' E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - right. destruct (dispatch flush s) as [bs sa]. cbn [snd].
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; pm_split; intros E; cbn beta iota in E;
      first [ apply pm_trailer in E; destruct E as [E1 E2]; unfold PMeq; rewrite E1, E2;
              rp_red; rewrite ?ls_fp; unfold clear_hash; rp_red; split; reflexivity
            | injection E as _ <-; unfold PMeq; rp_red; rewrite ?ls_fp; unfold clear_hash; rp_red;
              split; reflexivity ].
  - left. cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; split; reflexivity|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; split; reflexivity|].
    cbn beta iota in E. exact (pm_trailer s c s' E).
Qed.

Lemma ls_zh : forall s, d_ls (zlib_header s) = d_ls s.
Proof. reflexivity. Qed.
Lemma ls_gh : forall s, d_ls (gzip_header s) = d_ls s.
Proof. reflexivity. Qed.

(** deflate's result: the input's prevlen / matchlen, or dispatch's from a state with the input's configuration,
    prevlen and matchlen. *)
Lemma pm_deflate : forall flush t c t1, deflate flush t = DfRet c t1 ->
  PMeq t1 t \/ exists s0, d_cfg s0 = d_cfg t /\ PMeq s0 t /\ PMeq t1 (snd (dispatch flush s0)).
Proof.
  intros flush t c t1 H. unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. left; split; reflexivity. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. left; split; reflexivity. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. left; split; reflexivity. }
  (* the state deflate_body starts from: the input with last_flush set and maybe the queue drained *)
  assert (Hb : forall u, d_cfg u = d_cfg t -> PMeq u t -> deflate_body flush u = DfRet c t1 ->
    PMeq t1 t \/ exists s0, d_cfg s0 = d_cfg t /\ PMeq s0 t /\ PMeq t1 (snd (dispatch flush s0))).
  { clear H. intros u Cu Pu E. unfold deflate_body in E. cbv zeta in E.
    destruct (_ && negb _); cbn beta iota in E. { injection E as _ <-. left; exact Pu. }
    set (s0 := if (Z.eqb (d_status u) INIT_STATE) && (Z.eqb (d_wrap u) 0) then setD_status BUSY_STATE u else u) in E.
    assert (C0 : d_cfg s0 = d_cfg t /\ PMeq s0 t) by (unfold s0; destruct (_ && _); split; assumption).
    clearbody s0. destruct C0 as [C0 P0].
    destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
    - destruct (negb _); cbn beta iota in E.
      { injection E as _ <-. left. unfold PMeq in *. rp_red. rewrite ls_fp. cbn [zlib_header]. rp_red. exact P0. }
      destruct (pm_run _ _ _ _ E) as [X|X].
      + left. unfold PMeq in *. rewrite ls_fp, ls_zh in X. lia.
      + right. exists (flush_pending (zlib_header s0)). split; [|split; [|exact X]].
        * rewrite cf_flush_pending. cbn [zlib_header]. rp_red. exact C0.
        * unfold PMeq in *. rewrite ls_fp. cbn [zlib_header]. rp_red. exact P0.
    - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
      + destruct (negb _); cbn beta iota in E.
        { injection E as _ <-. left. unfold PMeq in *. rp_red. rewrite ls_fp. cbn [gzip_header]. rp_red. exact P0. }
        destruct (pm_run _ _ _ _ E) as [X|X].
        * left. unfold PMeq in *. rewrite ls_fp, ls_gh in X. lia.
        * right. exists (flush_pending (gzip_header s0)). split; [|split; [|exact X]].
          -- rewrite cf_flush_pending. cbn [gzip_header]. rp_red. exact C0.
          -- unfold PMeq in *. rewrite ls_fp. cbn [gzip_header]. rp_red. exact P0.
      + destruct (pm_run _ _ _ _ E) as [X|X].
        * left. unfold PMeq in *. lia.
        * right. exists s0. split; [exact C0|]. split; [exact P0 | exact X]. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. left. unfold PMeq. rp_red. rewrite ls_fp. split; reflexivity.
    + apply (Hb (flush_pending (setD_lastflush flush t)) ltac:(rewrite cf_flush_pending; reflexivity)
                  ltac:(unfold PMeq; rewrite ls_fp; split; reflexivity) H).
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. left. split; reflexivity.
    + exact (Hb (setD_lastflush flush t) eq_refl ltac:(split; reflexivity) H).
Qed.

(* ========================================================================== *)
(** ** 6. F2                                                                    *)
(* ========================================================================== *)

Theorem deflate_pl : forall flush t c t1, deflate flush t = DfRet c t1 -> rt_pl t -> rt_pl t1.
Proof.
  intros flush t c t1 H [Hs Ho]. pose proof (deflate_cfg _ _ _ _ H) as Ec.
  unfold rt_pl. rewrite Ec.
  destruct (pm_deflate _ _ _ _ H) as [[P M] | (s0 & C0 & [P0 M0] & [P M])].
  - split.
    + intros U. unfold SPl in *. rewrite P, M. exact (Hs U).
    + intros U. rewrite P. exact (Ho U).
  - split.
    + intros U. rewrite <- C0 in U. rewrite (dispatch_slow flush s0 U) in P, M.
      pose proof (sp_slow flush s0 ltac:(unfold SPl in *; rewrite P0, M0; rewrite C0 in U; exact (Hs U))) as S.
      unfold SPl in *. rewrite P, M. exact S.
    + intros U. rewrite <- C0 in U. rewrite (pl_dispatch_other flush s0 U) in P. rewrite P, P0.
      rewrite C0 in U. exact (Ho U).
Qed.

Lemma pm_params : forall lv sg t,
  ls_prevlen (d_ls (params_set lv sg t)) = ls_prevlen (d_ls t)
  /\ ls_matchlen (d_ls (params_set lv sg t)) = ls_matchlen (d_ls t).
Proof.
  intros lv sg t. unfold params_set. cbv zeta.
  destruct (negb _); [destruct (_ && _); [destruct (Z.eqb _ 1)|]|];
    unfold slide_hash, clear_hash; rp_red; split; reflexivity.
Qed.

Lemma uses_slow_dec : forall g, {uses_slow g} + {~ uses_slow g}.
Proof.
  intros g. unfold uses_slow.
  destruct (Z.eq_dec (dg_level g) 0) as [A|A]; [right; intros (X & _); exact (X A)|].
  destruct (Z.eq_dec (dg_strategy g) Z_HUFFMAN_ONLY) as [B|B]; [right; intros (_ & X & _); exact (X B)|].
  destruct (Z.eq_dec (dg_strategy g) Z_RLE) as [C|C]; [right; intros (_ & _ & X & _); exact (X C)|].
  destruct (cfg_func (dg_level g)) eqn:F.
  - right. intros (_ & _ & _ & X). discriminate X.
  - right. intros (_ & _ & _ & X). discriminate X.
  - left. split; [exact A|]. split; [exact B|]. split; [exact C | reflexivity].
Qed.

Theorem params_pl : forall lv sg t, rt_pl t ->
  (uses_slow (d_cfg t) -> ~ uses_slow (d_cfg (params_set lv sg t)) -> ls_matchlen (d_ls t) < MIN_MATCH) ->
  rt_pl (params_set lv sg t).
Proof.
  intros lv sg t [Hs Ho] Hm. destruct (pm_params lv sg t) as [P M].
  unfold rt_pl, SPl in *. rewrite P, M. split.
  - intros U Hp. destruct (uses_slow_dec (d_cfg t)) as [Ut|Ut].
    + exact (Hs Ut Hp).
    + pose proof (Ho Ut) as X. lia.
  - intros U. destruct (uses_slow_dec (d_cfg t)) as [Ut|Ut].
    + pose proof (Hm Ut U) as Hml. pose proof (Hs Ut) as Hsp.
      destruct (Z_lt_le_dec (ls_prevlen (d_ls t)) MIN_MATCH) as [X|X]; [exact X|]. specialize (Hsp X). lia.
    + exact (Ho Ut).
Qed.

Theorem pl_prevlen_lt3 : forall t, rt_pl t -> (uses_slow (d_cfg t) -> ls_matchlen (d_ls t) < MIN_MATCH) ->
  ls_prevlen (d_ls t) < MIN_MATCH.
Proof.
  intros t [Hs Ho] Hm. destruct (uses_slow_dec (d_cfg t)) as [Ut|Ut]; [|exact (Ho Ut)].
  pose proof (Hm Ut) as Hml. unfold SPl in Hs. pose proof (Hs Ut) as Hsp.
  destruct (Z_lt_le_dec (ls_prevlen (d_ls t)) MIN_MATCH) as [X|X]; [exact X|]. specialize (Hsp X). lia.
Qed.

