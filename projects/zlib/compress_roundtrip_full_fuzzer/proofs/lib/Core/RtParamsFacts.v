(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsFacts — two RT facts for deflateParams between deflate calls, shared by J2-M3 (RT side) and J2-M6
      (bridge pair) (            ,           ;                    , on pc-inflate's        item 2 and               's
             items 1, 4, 6)

    - F1, [rt_m0]: off level 0, [matches] is 0.  Release zlib counts [matches] only in deflate_stored's window slides
      (the tally macros have no [matches++]); init_block zeroes it; deflateParams zeroes it on leaving level 0.
    - F2, [rt_pl]: in deflate_slow, a match is never shorter than the one the previous trip found, unless the previous
      one was emitted ([MIN_MATCH <= prevlen -> prevlen < matchlen]); in every other function [prevlen < MIN_MATCH].
      So leaving deflate_slow at a block boundary (lookahead 0, hence matchlen < 3) leaves [prevlen < 3], which the
      fast walk (DfSide) and the bridge's ms_fast_inv need.

    PROVED here: [deflate_cfg] (deflate never changes [d_cfg]); [deflate_m0] / [params_m0] (F1); [deflate_pl] /
    [params_pl] (F2); [pl_prevlen_lt3].  Imports only Spec/PngModel, so both twins build it unchanged.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 0. The two predicates                                                   *)
(* ========================================================================== *)

Definition rt_m0 (t : DSt) : Prop := dg_level (d_cfg t) <> 0 -> ts_matches (d_ts t) = 0.

(** dispatch runs deflate_slow exactly here. *)
Definition uses_slow (g : DeflGeom) : Prop :=
  dg_level g <> 0 /\ dg_strategy g <> Z_HUFFMAN_ONLY /\ dg_strategy g <> Z_RLE /\ cfg_func (dg_level g) = DfSlow.

Definition SPl (l : LSt) : Prop := MIN_MATCH <= ls_prevlen l -> ls_prevlen l < ls_matchlen l.

Definition rt_pl (t : DSt) : Prop :=
  (uses_slow (d_cfg t) -> SPl (d_ls t)) /\ (~ uses_slow (d_cfg t) -> ls_prevlen (d_ls t) < MIN_MATCH).

Definition rp_st (r : DsStep) : DSt := match r with DsCont s => s | DsRet _ s => s | DsBreak s => s end.

(** Split the branches that decide the returned state's shape (and, with [all], every branch); the flush macro by
    its frame lemma [fbl]. *)
Ltac rp_split fbl :=
  repeat match goal with
  | |- context [if ?c then ?x else _] =>
      let T := type of x in
      lazymatch T with
      | DSt => destruct c
      | DsStep => destruct c
      | prod _ DSt => destruct c
      | DfOut => destruct c
      end
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in
      destruct (flush_block a b) as [o s4] eqn:E; apply fbl in E; destruct o
  end.

Ltac rp_split_all fbl :=
  repeat match goal with
  | |- context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in
      destruct (flush_block a b) as [o s4] eqn:E; apply fbl in E; destruct o
  end.

Ltac rp_red :=
  cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
       ls_prevlen ls_matchlen setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
       setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert setL_highwater
       setL_windowsize ts_matches set_trees set_maxcode set_blcount set_heap set_heaplen set_heapmax set_depth
       set_symbuf set_symnext set_optlen set_statlen set_matches set_bw set_tree set_max] in *.

(* ========================================================================== *)
(** ** 1. deflate never changes the configuration                              *)
(* ========================================================================== *)

Lemma cf_flush_pending : forall s, d_cfg (flush_pending s) = d_cfg s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma cf_fbo : forall last s, d_cfg (flush_block_only last s) = d_cfg s.
Proof. intros last s. unfold flush_block_only. cbv zeta. rewrite cf_flush_pending. reflexivity. Qed.

Lemma cf_fb : forall last s o s', flush_block last s = (o, s') -> d_cfg s' = d_cfg s.
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as _ <-; apply cf_fbo.
Qed.

Lemma cf_fill : forall b s, d_cfg (fill_if b s) = d_cfg s.
Proof. intros [] s; reflexivity. Qed.

Ltac cf_close := rp_red; rewrite ?cf_fbo, ?cf_flush_pending, ?cf_fill in *; rp_red; try congruence; try reflexivity.

Lemma cf_ds_body : forall flush s, d_cfg (rp_st (ds_body flush s)) = d_cfg s.
Proof.
  intros flush s. unfold ds_body. cbv zeta.
  (*           the frame property never reads the final match state; hide how it was built (the Qed
     re-checked every copy of it in every branch). *)
  match goal with |- context [setD_ls ?L s] => generalize L; intros l2 end.
  rp_split cf_fb; cf_close.
Qed.
Lemma cf_df_body : forall flush s, d_cfg (rp_st (df_body flush s)) = d_cfg s.
Proof. intros flush s. unfold df_body. cbv zeta. rp_split cf_fb; cf_close. Qed.
Lemma cf_dr_body : forall flush s, d_cfg (rp_st (dr_body flush s)) = d_cfg s.
Proof. intros flush s. unfold dr_body. cbv zeta. rp_split cf_fb; cf_close. Qed.
Lemma cf_dh_body : forall flush s, d_cfg (rp_st (dh_body flush s)) = d_cfg s.
Proof. intros flush s. unfold dh_body. cbv zeta. rp_split cf_fb; cf_close. Qed.

Lemma cf_ds_step : forall flush s, d_cfg (rp_st (ds_step flush s)) = d_cfg s.
Proof. intros flush s. unfold ds_step, ds_fill. rp_split cf_fb; rp_red; rewrite ?cf_ds_body, ?cf_fill; reflexivity. Qed.
Lemma cf_df_step : forall flush s, d_cfg (rp_st (df_step flush s)) = d_cfg s.
Proof. intros flush s. unfold df_step, ds_fill. rp_split cf_fb; rp_red; rewrite ?cf_df_body, ?cf_fill; reflexivity. Qed.
Lemma cf_dr_step : forall flush s, d_cfg (rp_st (dr_step flush s)) = d_cfg s.
Proof. intros flush s. unfold dr_step, dr_fill. rp_split cf_fb; rp_red; rewrite ?cf_dr_body, ?cf_fill; reflexivity. Qed.
Lemma cf_dh_step : forall flush s, d_cfg (rp_st (dh_step flush s)) = d_cfg s.
Proof. intros flush s. unfold dh_step, dh_fill. rp_split cf_fb; rp_red; rewrite ?cf_dh_body, ?cf_fill; reflexivity. Qed.

Lemma cf_ds_loop : forall fuel flush s, d_cfg (snd (ds_loop fuel flush s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [ds_loop]; [reflexivity|].
  pose proof (cf_ds_step flush s) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.
Lemma cf_df_loop : forall fuel flush s, d_cfg (snd (df_loop fuel flush s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [df_loop]; [reflexivity|].
  pose proof (cf_df_step flush s) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.
Lemma cf_dr_loop : forall fuel flush s, d_cfg (snd (dr_loop fuel flush s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dr_loop]; [reflexivity|].
  pose proof (cf_dr_step flush s) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.
Lemma cf_dh_loop : forall fuel flush s, d_cfg (snd (dh_loop fuel flush s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dh_loop]; [reflexivity|].
  pose proof (cf_dh_step flush s) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

Lemma cf_ds_tail : forall flush e si s, d_cfg (snd (ds_tail flush e si s)) = d_cfg s.
Proof. intros flush e si s. unfold ds_tail. cbv zeta. rp_split cf_fb; cf_close. Qed.

Lemma cf_slow : forall flush s, d_cfg (snd (deflate_slow flush s)) = d_cfg s.
Proof.
  intros flush s. unfold deflate_slow. pose proof (cf_ds_loop (ds_fuel s) flush s) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_fast : forall flush s, d_cfg (snd (deflate_fast flush s)) = d_cfg s.
Proof.
  intros flush s. unfold deflate_fast. pose proof (cf_df_loop (ds_fuel s) flush s) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_rle : forall flush s, d_cfg (snd (deflate_rle flush s)) = d_cfg s.
Proof.
  intros flush s. unfold deflate_rle. pose proof (cf_dr_loop (ds_fuel s) flush s) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_huff : forall flush s, d_cfg (snd (deflate_huff flush s)) = d_cfg s.
Proof.
  intros flush s. unfold deflate_huff. pose proof (cf_dh_loop (ds_fuel s) flush s) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite cf_ds_tail]; exact H.
Qed.

Lemma cf_dst_step : forall flush mb s, d_cfg (snd (dst_step flush mb s)) = d_cfg s.
Proof. intros flush mb s. unfold dst_step. cbv zeta. rp_split cf_fb; cf_close. Qed.
Lemma cf_dst_loop : forall fuel flush mb s, d_cfg (snd (dst_loop fuel flush mb s)) = d_cfg s.
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [reflexivity|].
  pose proof (cf_dst_step flush mb s) as H.
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in H |- *; [exact H|].
  destruct (Z.eqb last 0); cbn [snd]; [rewrite IH|]; exact H.
Qed.
Lemma cf_dst_win : forall g used s, d_cfg (dst_win_update g used s) = d_cfg s.
Proof. intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity. Qed.
Lemma cf_dst_hw : forall s, d_cfg (dst_highwater s) = d_cfg s.
Proof. intros s. unfold dst_highwater. destruct (Z.ltb _ _); reflexivity. Qed.

(** What deflate_stored's tail keeps, by one walk over its lets ([LetStep.keep_lets]), for all the fields that the
    RtParams files read. *)
Definition ls_same (a b : LSt) : Prop :=
  ls_lookahead b = ls_lookahead a /\ ls_matchlen b = ls_matchlen a /\ ls_prevlen b = ls_prevlen a
  /\ ls_matchavail b = ls_matchavail a.
Definition sn_same (a b : TSt) : Prop := ts_symnext b = ts_symnext a.
Definition st_same (a b : DSt) : Prop :=
  d_cfg b = d_cfg a /\ d_lastflush b = d_lastflush a /\ sn_same (d_ts a) (d_ts b) /\ ls_same (d_ls a) (d_ls b).

Lemma st_same_fp : forall s x, st_same s x -> st_same s (flush_pending x).
Proof. intros s x K. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); exact K. Qed.

Local Definition res_same (s : DSt) (r : BlockState * DSt) : Prop := st_same s (snd r).
Local Definition win_same (s : DSt) (p : LSt * Z * bool) : Prop := ls_same (d_ls s) (fst (fst p)).

Lemma dst_tail_frame : forall flush g s, st_same s (snd (dst_tail flush g s)).
Proof.
  intros flush g s. change (res_same s (dst_tail flush g s)).
  assert (K0 : st_same s s) by (repeat split).
  cbv beta delta [dst_tail].
  LetStep.keep_lets
    ltac:(fun v => lazymatch type of v with
      | DSt => constr:(st_same s) | LSt => constr:(ls_same (d_ls s)) | TSt => constr:(sn_same (d_ts s))
      | (LSt * Z * bool)%type => constr:(win_same s) | _ => constr:(True) end)
    ltac:(idtac; first
      [ match goal with K : st_same s _ |- st_same s (flush_pending _) => exact (st_same_fp _ _ K) end
      | lazymatch goal with |- st_same _ _ => split; [|split; [|split]] | _ => idtac end;
        match goal with
        | K : st_same s _ |- _ => exact K
        | K : ls_same _ _ |- _ => exact K
        | K : win_same _ _ |- _ => exact K
        | K : sn_same _ _ |- _ => exact K
        | K : st_same s _ |- _ => first [exact (proj1 K) | exact (proj1 (proj2 K)) | exact (proj1 (proj2 (proj2 K)))
                                        | exact (proj2 (proj2 (proj2 K)))]
        end ]).
Qed.
Lemma cf_dst_tail : forall flush g s, d_cfg (snd (dst_tail flush g s)) = d_cfg s.
Proof. intros flush g s. exact (proj1 (dst_tail_frame flush g s)). Qed.
Lemma cf_stored : forall flush s, d_cfg (snd (deflate_stored flush s)) = d_cfg s.
Proof.
  intros flush s. unfold deflate_stored. cbv zeta.
  destruct (negb _); cbn [snd]; rewrite ?cf_dst_tail, cf_dst_hw, cf_dst_win, cf_dst_loop; reflexivity.
Qed.

Lemma cf_dispatch : forall flush s, d_cfg (snd (dispatch flush s)) = d_cfg s.
Proof.
  intros flush s. unfold dispatch. cbv zeta.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [apply cf_stored|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [apply cf_huff|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [apply cf_rle|].
  destruct (cfg_func (dg_level (d_cfg s))); [apply cf_stored | apply cf_fast | apply cf_slow].
Qed.

Lemma cf_trailer : forall s c s', deflate_trailer s = DfRet c s' -> d_cfg s' = d_cfg s.
Proof.
  intros s c s' E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  destruct (Z.ltb 0 _); rp_red; rewrite cf_flush_pending; reflexivity.
Qed.

Lemma cf_run : forall flush s c s', deflate_run flush s = DfRet c s' -> d_cfg s' = d_cfg s.
Proof.
  intros flush s c s' E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - pose proof (cf_dispatch flush s) as Hd.
    destruct (dispatch flush s) as [bs sa]. cbn [snd] in Hd.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; rp_split cf_fb; intros E; cbn beta iota in E;
      first [ apply cf_trailer in E; rp_red; rewrite E; rp_red; rewrite ?cf_flush_pending; rp_red; congruence
            | injection E as _ <-; rp_red; rewrite ?cf_flush_pending; rp_red; congruence ].
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; reflexivity|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; reflexivity|].
    cbn beta iota in E. exact (cf_trailer s c s' E).
Qed.

Lemma cf_body : forall flush s c s', deflate_body flush s = DfRet c s' -> d_cfg s' = d_cfg s.
Proof.
  intros flush s c s' E. unfold deflate_body in E. cbv zeta in E.
  destruct (_ && negb _). { injection E as _ <-. reflexivity. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (L0 : d_cfg s0 = d_cfg s) by (unfold s0; destruct (_ && _); reflexivity).
  clearbody s0.
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - destruct (negb _); cbn beta iota in E. { injection E as _ <-. rp_red. rewrite cf_flush_pending. exact L0. }
    apply cf_run in E. rewrite cf_flush_pending in E. cbn [zlib_header d_cfg setD_status setD_strm setD_ts] in E.
    rewrite L0 in E. exact E.
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + destruct (negb _); cbn beta iota in E. { injection E as _ <-. rp_red. rewrite cf_flush_pending. exact L0. }
      apply cf_run in E. rewrite cf_flush_pending in E.
      cbn [gzip_header d_cfg setD_status setD_strm setD_ts] in E.
      rewrite L0 in E. exact E.
    + apply cf_run in E. rewrite L0 in E. exact E.
Qed.

Theorem deflate_cfg : forall flush t c t1, deflate flush t = DfRet c t1 -> d_cfg t1 = d_cfg t.
Proof.
  intros flush t c t1 H. unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. reflexivity. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. reflexivity. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. reflexivity. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. rp_red. rewrite cf_flush_pending. reflexivity.
    + apply cf_body in H. rewrite cf_flush_pending in H. exact H.
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. reflexivity.
    + apply cf_body in H. exact H.
Qed.

(* ========================================================================== *)
(** ** 2. F1: matches stays 0 off level 0                                     *)
(* ========================================================================== *)

Lemma m_tally_lit : forall c se ts, ts_matches (snd (tr_tally_lit c se ts)) = ts_matches ts.
Proof. reflexivity. Qed.
Lemma m_tally_dist : forall d n se ts, ts_matches (snd (tr_tally_dist d n se ts)) = ts_matches ts.
Proof. reflexivity. Qed.
Lemma m_align : forall ts, ts_matches (tr_align ts) = ts_matches ts.
Proof. reflexivity. Qed.
Lemma m_stored_block : forall dat n last ts, ts_matches (tr_stored_block dat n last ts) = ts_matches ts.
Proof. reflexivity. Qed.
Lemma m_trfb : forall buf sl last lv st dt ts, ts_matches (snd (tr_flush_block buf sl last lv st dt ts)) = 0.
Proof. intros. unfold tr_flush_block. destruct (Z.ltb 0 lv); destruct (Z.eqb last 0); reflexivity. Qed.

Lemma m_fp : forall s, ts_matches (d_ts (flush_pending s)) = ts_matches (d_ts s).
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma m_fbo : forall last s, ts_matches (d_ts (flush_block_only last s)) = 0.
Proof. intros last s. unfold flush_block_only. cbv zeta. rewrite m_fp. cbn [d_ts setD_ls setD_ts]. apply m_trfb. Qed.

Lemma m_fb : forall last s o s', flush_block last s = (o, s') -> ts_matches (d_ts s') = 0.
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as _ <-; apply m_fbo.
Qed.

Lemma m_fill : forall b s, d_ts (fill_if b s) = d_ts s.
Proof. intros [] s; reflexivity. Qed.

Ltac m_close H :=
  rp_red; rewrite ?m_tally_lit, ?m_tally_dist, ?m_fbo, ?m_fp, ?m_fill, ?m_align, ?m_stored_block in *; rp_red;
  first [exact H | assumption | reflexivity].

Lemma m_ds_body : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (ds_body flush s))) = 0.
Proof.
  intros flush s H. unfold ds_body. cbv zeta.
  (*           the frame property never reads the final match state; hide how it was built (the Qed
     re-checked every copy of it in every branch). *)
  match goal with |- context [setD_ls ?L s] => generalize L; intros l2 end.
  rp_split m_fb; m_close H.
Qed.
Lemma m_df_body : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (df_body flush s))) = 0.
Proof. intros flush s H. unfold df_body. cbv zeta. rp_split m_fb; m_close H. Qed.
Lemma m_dr_body : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (dr_body flush s))) = 0.
Proof. intros flush s H. unfold dr_body. cbv zeta. rp_split m_fb; m_close H. Qed.
Lemma m_dh_body : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (dh_body flush s))) = 0.
Proof. intros flush s H. unfold dh_body. cbv zeta. rp_split m_fb; m_close H. Qed.

Lemma m_ds_step : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (ds_step flush s))) = 0.
Proof.
  intros flush s H. unfold ds_step, ds_fill. rp_split m_fb; cbn [rp_st];
    first [apply m_ds_body; rewrite m_fill; exact H | rewrite m_fill; exact H].
Qed.
Lemma m_df_step : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (df_step flush s))) = 0.
Proof.
  intros flush s H. unfold df_step, ds_fill. rp_split m_fb; cbn [rp_st];
    first [apply m_df_body; rewrite m_fill; exact H | rewrite m_fill; exact H].
Qed.
Lemma m_dr_step : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (dr_step flush s))) = 0.
Proof.
  intros flush s H. unfold dr_step, dr_fill. rp_split m_fb; cbn [rp_st];
    first [apply m_dr_body; rewrite m_fill; exact H | rewrite m_fill; exact H].
Qed.
Lemma m_dh_step : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (rp_st (dh_step flush s))) = 0.
Proof.
  intros flush s H. unfold dh_step, dh_fill. rp_split m_fb; cbn [rp_st];
    first [apply m_dh_body; rewrite m_fill; exact H | rewrite m_fill; exact H].
Qed.

Lemma m_ds_loop : forall fuel flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (ds_loop fuel flush s))) = 0.
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [ds_loop]; [exact H0|].
  pose proof (m_ds_step flush s H0) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma m_df_loop : forall fuel flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (df_loop fuel flush s))) = 0.
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [df_loop]; [exact H0|].
  pose proof (m_df_step flush s H0) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma m_dr_loop : forall fuel flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (dr_loop fuel flush s))) = 0.
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [dr_loop]; [exact H0|].
  pose proof (m_dr_step flush s H0) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma m_dh_loop : forall fuel flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (dh_loop fuel flush s))) = 0.
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [dh_loop]; [exact H0|].
  pose proof (m_dh_step flush s H0) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.

Lemma m_ds_tail : forall flush e si s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (ds_tail flush e si s))) = 0.
Proof. intros flush e si s H. unfold ds_tail. cbv zeta. rp_split m_fb; m_close H. Qed.

Lemma m_slow : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (deflate_slow flush s))) = 0.
Proof.
  intros flush s H0. unfold deflate_slow. pose proof (m_ds_loop (ds_fuel s) flush s H0) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (m_ds_tail _ _ _ _ H)].
Qed.
Lemma m_fast : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (deflate_fast flush s))) = 0.
Proof.
  intros flush s H0. unfold deflate_fast. pose proof (m_df_loop (ds_fuel s) flush s H0) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (m_ds_tail _ _ _ _ H)].
Qed.
Lemma m_rle : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (deflate_rle flush s))) = 0.
Proof.
  intros flush s H0. unfold deflate_rle. pose proof (m_dr_loop (ds_fuel s) flush s H0) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (m_ds_tail _ _ _ _ H)].
Qed.
Lemma m_huff : forall flush s, ts_matches (d_ts s) = 0 -> ts_matches (d_ts (snd (deflate_huff flush s))) = 0.
Proof.
  intros flush s H0. unfold deflate_huff. pose proof (m_dh_loop (ds_fuel s) flush s H0) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (m_ds_tail _ _ _ _ H)].
Qed.

Lemma cfg_func_stored : forall lv, lv <> 0 -> cfg_func lv <> DfStored.
Proof.
  intros lv H. unfold cfg_func. replace (Z.eqb lv 0) with false by (symmetry; apply Z.eqb_neq; exact H).
  destruct (Z.leb lv 3); discriminate.
Qed.

Lemma m_dispatch : forall flush s, dg_level (d_cfg s) <> 0 -> ts_matches (d_ts s) = 0 ->
  ts_matches (d_ts (snd (dispatch flush s))) = 0.
Proof.
  intros flush s Hl H. unfold dispatch. cbv zeta.
  replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; exact Hl).
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (m_huff _ _ H)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (m_rle _ _ H)|].
  pose proof (cfg_func_stored _ Hl) as Hs.
  destruct (cfg_func (dg_level (d_cfg s))); [exfalso; exact (Hs eq_refl) | exact (m_fast _ _ H) | exact (m_slow _ _ H)].
Qed.

Lemma m_trailer : forall s c s', deflate_trailer s = DfRet c s' -> ts_matches (d_ts s') = ts_matches (d_ts s).
Proof.
  intros s c s' E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  destruct (Z.ltb 0 _); rp_red; rewrite m_fp; rp_red; destruct (Z.eqb (d_wrap s) 2); reflexivity.
Qed.

Lemma m_run : forall flush s c s', deflate_run flush s = DfRet c s' -> dg_level (d_cfg s) <> 0 ->
  ts_matches (d_ts s) = 0 -> ts_matches (d_ts s') = 0.
Proof.
  intros flush s c s' E Hl H0. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - pose proof (m_dispatch flush s Hl H0) as Hd.
    destruct (dispatch flush s) as [bs sa]. cbn [snd] in Hd.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; rp_split m_fb; intros E; cbn beta iota in E;
      first [ apply m_trailer in E; rewrite E; m_close Hd
            | injection E as _ <-; m_close Hd ].
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; exact H0|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; exact H0|].
    cbn beta iota in E. rewrite (m_trailer s c s' E). exact H0.
Qed.

Lemma m_zlib_header : forall s, ts_matches (d_ts (zlib_header s)) = ts_matches (d_ts s).
Proof. intros s. unfold zlib_header. cbv zeta. destruct (negb _); reflexivity. Qed.
Lemma m_gzip_header : forall s, ts_matches (d_ts (gzip_header s)) = ts_matches (d_ts s).
Proof. reflexivity. Qed.

Lemma m_body : forall flush s c s', deflate_body flush s = DfRet c s' -> dg_level (d_cfg s) <> 0 ->
  ts_matches (d_ts s) = 0 -> ts_matches (d_ts s') = 0.
Proof.
  intros flush s c s' E Hl H0. unfold deflate_body in E. cbv zeta in E.
  destruct (_ && negb _). { injection E as _ <-. exact H0. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (L0 : d_cfg s0 = d_cfg s /\ d_ts s0 = d_ts s) by (unfold s0; destruct (_ && _); split; reflexivity).
  clearbody s0. destruct L0 as [L0 L1].
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - destruct (negb _); cbn beta iota in E.
    { injection E as _ <-. rp_red. rewrite m_fp, m_zlib_header, L1. exact H0. }
    apply (m_run _ _ _ _ E).
    + rewrite cf_flush_pending. cbn [zlib_header d_cfg setD_status setD_strm setD_ts]. rewrite L0. exact Hl.
    + rewrite m_fp, m_zlib_header, L1. exact H0.
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + destruct (negb _); cbn beta iota in E.
      { injection E as _ <-. rp_red. rewrite m_fp, m_gzip_header, L1. exact H0. }
      apply (m_run _ _ _ _ E).
      * rewrite cf_flush_pending. cbn [gzip_header d_cfg setD_status setD_strm setD_ts]. rewrite L0. exact Hl.
      * rewrite m_fp, m_gzip_header, L1. exact H0.
    + apply (m_run _ _ _ _ E); [rewrite L0; exact Hl | rewrite L1; exact H0].
Qed.

Theorem deflate_m0 : forall flush t c t1, deflate flush t = DfRet c t1 -> rt_m0 t -> rt_m0 t1.
Proof.
  intros flush t c t1 H Hm. unfold rt_m0. rewrite (deflate_cfg _ _ _ _ H). intros Hl.
  pose proof (Hm Hl) as H0. clear Hm.
  unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. exact H0. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. exact H0. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. exact H0. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. rp_red. rewrite m_fp. exact H0.
    + apply (m_body _ _ _ _ H); [rewrite cf_flush_pending; exact Hl | rewrite m_fp; exact H0].
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. exact H0.
    + exact (m_body _ _ _ _ H Hl H0).
Qed.

Theorem params_m0 : forall lv sg t, rt_m0 t -> rt_m0 (params_set lv sg t).
Proof.
  intros lv sg t Hm. unfold rt_m0 in *. unfold params_set. cbv zeta.
  destruct (Z.eqb_spec (dg_level (d_cfg t)) lv) as [E|E]; cbn [negb].
  - cbn [d_cfg d_ts setD_cfg dg_set_strategy dg_level]. exact Hm.
  - destruct (Z.eqb_spec (dg_level (d_cfg t)) 0) as [E0|E0]; cbn [andb].
    + destruct (Z.eqb_spec (ts_matches (d_ts t)) 0) as [M0|M0]; cbn [negb].
      * intros _. cbn [d_ts setD_cfg]. exact M0.
      * intros _. cbn [d_ts setD_cfg setD_ts setD_ls set_matches ts_matches]. reflexivity.
    + cbn [d_cfg d_ts setD_cfg dg_set_strategy dg_set_level dg_level]. intros _. exact (Hm E0).
Qed.

