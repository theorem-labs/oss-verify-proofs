(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsLf — RT's [last_flush] across deflate ([deflate_lf], moved here from J2M3/M3Lf.v), and pc-inflate's
      [lf_fresh] (r5): a state whose [last_flush] is -2 is a fresh one (            ,           ; shared by J2-M3 and
      J2-M6 with RtParamsFacts / RtParamsPl;                      )

    deflate.c sets [s->last_flush = flush] at :965 and [-1] at its "avoid repeated useless flush" returns; nothing
    else writes it.  RT's compression functions, the header and trailer writers, [flush_pending] and the
    [FLUSH_BLOCK] macros only touch the window, the trees, the stream and the status, so they keep it.

    PROVED here: [deflate_lf : DeflateLf] (every function of the deflate call tree, by unfolding); [deflate_fresh],
    [params_fresh], [fresh_init]; and the init facts of F1 / F2, [m0_init] and [pl_init].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.RtParamsFacts.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

(** The model fact behind M3Sf0's [lf_ok]: deflate returns its input, or a state whose [last_flush] is the call's
    flush (deflate.c:965) or -1 (:977 / :1047 / :1069 / :1095).  (r2: defined here, so M3Sf0 can use the proof.) *)
Definition DeflateLf : Prop :=
  forall flush t c t1, deflate flush t = DfRet c t1 -> t1 = t \/ d_lastflush t1 = flush \/ d_lastflush t1 = -1.

(** ** 1. The writers and the macros *)

Definition ds_st (r : DsStep) : DSt := match r with DsCont s => s | DsRet _ s => s | DsBreak s => s end.

Lemma lf_flush_pending : forall s, d_lastflush (flush_pending s) = d_lastflush s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma lf_fbo : forall last s, d_lastflush (flush_block_only last s) = d_lastflush s.
Proof. intros last s. unfold flush_block_only. cbv zeta. rewrite lf_flush_pending. reflexivity. Qed.

Lemma lf_fb : forall last s o s', flush_block last s = (o, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as _ <-; apply lf_fbo.
Qed.

Lemma lf_fill : forall b s, d_lastflush (fill_if b s) = d_lastflush s.
Proof. intros [] s; reflexivity. Qed.

(** Split every branch that decides the shape of the returned state; the flush macro by its lemma. *)
Ltac lf_split :=
  repeat match goal with
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in
      destruct (flush_block a b) as [o s4] eqn:E; apply lf_fb in E; destruct o
  | |- context [if ?c then ?x else _] =>
      let T := type of x in
      lazymatch T with
      | DSt => destruct c
      | DsStep => destruct c
      | prod _ DSt => destruct c
      | DfOut => destruct c
      end
  end.

(** The same, shape branches FIRST: a flush macro whose argument still holds an undecided branch would leave that
    branch in the macro's lemma, where [destruct] does not reach. *)
Ltac lf_split2 :=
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
      destruct (flush_block a b) as [o s4] eqn:E; apply lf_fb in E; destruct o
  end.

Ltac lf_red :=
  cbn [ds_st fst snd d_lastflush setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush] in *.

Ltac lf_close :=
  lf_red; rewrite ?lf_fbo, ?lf_flush_pending, ?lf_fill in *; lf_red; try congruence; try reflexivity.

(** ** 2. The four lz / huff / rle bodies, steps, loops, and the common tail *)

Lemma lf_ds_body : forall flush s, d_lastflush (ds_st (ds_body flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold ds_body. cbv zeta.
  (*           the frame property never reads the final match state; hide how it was built (the Qed
     re-checked every copy of it in every branch). *)
  match goal with |- context [setD_ls ?L s] => generalize L; intros l2 end.
  lf_split; lf_close.
Qed.

Lemma lf_df_body : forall flush s, d_lastflush (ds_st (df_body flush s)) = d_lastflush s.
Proof. intros flush s. unfold df_body. cbv zeta. lf_split; lf_close. Qed.

Lemma lf_dr_body : forall flush s, d_lastflush (ds_st (dr_body flush s)) = d_lastflush s.
Proof. intros flush s. unfold dr_body. cbv zeta. lf_split; lf_close. Qed.

Lemma lf_dh_body : forall flush s, d_lastflush (ds_st (dh_body flush s)) = d_lastflush s.
Proof. intros flush s. unfold dh_body. cbv zeta. lf_split; lf_close. Qed.

Lemma lf_ds_step : forall flush s, d_lastflush (ds_st (ds_step flush s)) = d_lastflush s.
Proof. intros flush s. unfold ds_step, ds_fill. lf_split; lf_red; rewrite ?lf_ds_body, ?lf_fill; reflexivity. Qed.

Lemma lf_df_step : forall flush s, d_lastflush (ds_st (df_step flush s)) = d_lastflush s.
Proof. intros flush s. unfold df_step, ds_fill. lf_split; lf_red; rewrite ?lf_df_body, ?lf_fill; reflexivity. Qed.

Lemma lf_dr_step : forall flush s, d_lastflush (ds_st (dr_step flush s)) = d_lastflush s.
Proof. intros flush s. unfold dr_step, dr_fill. lf_split; lf_red; rewrite ?lf_dr_body, ?lf_fill; reflexivity. Qed.

Lemma lf_dh_step : forall flush s, d_lastflush (ds_st (dh_step flush s)) = d_lastflush s.
Proof. intros flush s. unfold dh_step, dh_fill. lf_split; lf_red; rewrite ?lf_dh_body, ?lf_fill; reflexivity. Qed.

Lemma lf_ds_loop : forall fuel flush s, d_lastflush (snd (ds_loop fuel flush s)) = d_lastflush s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [ds_loop]; [reflexivity|].
  pose proof (lf_ds_step flush s) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [ds_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

Lemma lf_df_loop : forall fuel flush s, d_lastflush (snd (df_loop fuel flush s)) = d_lastflush s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [df_loop]; [reflexivity|].
  pose proof (lf_df_step flush s) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [ds_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

Lemma lf_dr_loop : forall fuel flush s, d_lastflush (snd (dr_loop fuel flush s)) = d_lastflush s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dr_loop]; [reflexivity|].
  pose proof (lf_dr_step flush s) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [ds_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

Lemma lf_dh_loop : forall fuel flush s, d_lastflush (snd (dh_loop fuel flush s)) = d_lastflush s.
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dh_loop]; [reflexivity|].
  pose proof (lf_dh_step flush s) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [ds_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

Lemma lf_ds_tail : forall flush e si s, d_lastflush (snd (ds_tail flush e si s)) = d_lastflush s.
Proof. intros flush e si s. unfold ds_tail. cbv zeta. lf_split2; lf_close. Qed.

Lemma lf_slow : forall flush s, d_lastflush (snd (deflate_slow flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold deflate_slow. pose proof (lf_ds_loop (ds_fuel s) flush s) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite lf_ds_tail]; exact H.
Qed.

Lemma lf_fast : forall flush s, d_lastflush (snd (deflate_fast flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold deflate_fast. pose proof (lf_df_loop (ds_fuel s) flush s) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite lf_ds_tail]; exact H.
Qed.

Lemma lf_rle : forall flush s, d_lastflush (snd (deflate_rle flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold deflate_rle. pose proof (lf_dr_loop (ds_fuel s) flush s) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite lf_ds_tail]; exact H.
Qed.

Lemma lf_huff : forall flush s, d_lastflush (snd (deflate_huff flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold deflate_huff. pose proof (lf_dh_loop (ds_fuel s) flush s) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite lf_ds_tail]; exact H.
Qed.

(** ** 3. The stored path *)

Lemma lf_dst_step : forall flush mb s, d_lastflush (snd (dst_step flush mb s)) = d_lastflush s.
Proof. intros flush mb s. unfold dst_step. cbv zeta. lf_split2; lf_close. Qed.

Lemma lf_dst_loop : forall fuel flush mb s, d_lastflush (snd (dst_loop fuel flush mb s)) = d_lastflush s.
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [reflexivity|].
  pose proof (lf_dst_step flush mb s) as H.
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in H |- *; [exact H|].
  destruct (Z.eqb last 0); cbn [snd]; [rewrite IH|]; exact H.
Qed.

Lemma lf_dst_win : forall g used s, d_lastflush (dst_win_update g used s) = d_lastflush s.
Proof. intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity. Qed.

Lemma lf_dst_hw : forall s, d_lastflush (dst_highwater s) = d_lastflush s.
Proof. intros s. unfold dst_highwater. destruct (Z.ltb _ _); reflexivity. Qed.

Lemma lf_dst_tail : forall flush g s, d_lastflush (snd (dst_tail flush g s)) = d_lastflush s.
Proof. intros flush g s. exact (proj1 (proj2 (dst_tail_frame flush g s))). Qed.

Lemma lf_stored : forall flush s, d_lastflush (snd (deflate_stored flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold deflate_stored. cbv zeta.
  destruct (negb _); cbn [snd]; rewrite ?lf_dst_tail, lf_dst_hw, lf_dst_win, lf_dst_loop; reflexivity.
Qed.

Lemma lf_dispatch : forall flush s, d_lastflush (snd (dispatch flush s)) = d_lastflush s.
Proof.
  intros flush s. unfold dispatch. cbv zeta.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [apply lf_stored|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [apply lf_huff|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [apply lf_rle|].
  destruct (cfg_func (dg_level (d_cfg s))); [apply lf_stored | apply lf_fast | apply lf_slow].
Qed.

(** ** 4. The call *)

Lemma lf_trailer : forall s c s', deflate_trailer s = DfRet c s' -> d_lastflush s' = d_lastflush s.
Proof.
  intros s c s' E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  destruct (Z.ltb 0 _); lf_red; rewrite lf_flush_pending; reflexivity.
Qed.

Lemma lf_run : forall flush s c s', deflate_run flush s = DfRet c s' ->
  d_lastflush s' = d_lastflush s \/ d_lastflush s' = -1.
Proof.
  intros flush s c s' E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - pose proof (lf_dispatch flush s) as Hd.
    destruct (dispatch flush s) as [bs sa]. cbn [snd] in Hd.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; lf_split2; intros E; cbn beta iota in E;
      first [ apply lf_trailer in E; left; lf_red; rewrite E; lf_red; rewrite ?lf_flush_pending; lf_red;
              congruence
            | injection E as _ <-; lf_red; rewrite ?lf_flush_pending; lf_red;
              first [ right; reflexivity | left; congruence ] ].
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; left; reflexivity|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; left; reflexivity|].
    left. cbn beta iota in E. exact (lf_trailer s c s' E).
Qed.

Lemma lf_body : forall flush s c s', deflate_body flush s = DfRet c s' ->
  d_lastflush s' = d_lastflush s \/ d_lastflush s' = -1.
Proof.
  intros flush s c s' E. unfold deflate_body in E. cbv zeta in E.
  destruct (_ && negb _). { injection E as _ <-. left; reflexivity. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (L0 : d_lastflush s0 = d_lastflush s) by (unfold s0; destruct (_ && _); reflexivity).
  clearbody s0.
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - destruct (negb _); cbn beta iota in E. { injection E as _ <-. right; reflexivity. }
    apply lf_run in E. rewrite lf_flush_pending in E. cbn [zlib_header d_lastflush setD_status setD_strm setD_ts] in E.
    rewrite L0 in E. exact E.
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + destruct (negb _); cbn beta iota in E. { injection E as _ <-. right; reflexivity. }
      apply lf_run in E. rewrite lf_flush_pending in E.
      cbn [gzip_header d_lastflush setD_status setD_strm setD_ts] in E.
      rewrite L0 in E. exact E.
    + apply lf_run in E. rewrite L0 in E. exact E.
Qed.

Theorem deflate_lf : DeflateLf.
Proof.
  intros flush t c t1 H. unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  right.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. right; reflexivity.
    + apply lf_body in H. rewrite lf_flush_pending in H. cbn [d_lastflush setD_lastflush] in H. exact H.
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. left; reflexivity.
    + apply lf_body in H. cbn [d_lastflush setD_lastflush] in H. exact H.
Qed.


(* ========================================================================== *)
(** ** 5. lf_fresh (pc-inflate's r5)                                            *)
(* ========================================================================== *)

Definition lf_fresh (t : DSt) : Prop :=
  d_lastflush t = -2 ->
  ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t) /\ ls_matchavail (d_ls t) = 0.

Theorem deflate_fresh : forall flush t c t1, deflate flush t = DfRet c t1 -> lf_fresh t -> lf_fresh t1.
Proof.
  intros flush t c t1 H Hf Hl.
  destruct (Z_lt_le_dec flush 0) as [Hn|Hn].
  - unfold deflate in H.
    replace ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)) with true in H
      by (symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact Hn).
    injection H as _ <-. exact (Hf Hl).
  - destruct (deflate_lf _ _ _ _ H) as [E|[E|E]].
    + subst t1. exact (Hf Hl).
    + rewrite E in Hl. lia.
    + rewrite E in Hl. lia.
Qed.

Theorem params_fresh : forall lv sg t, lf_fresh t -> lf_fresh (params_set lv sg t).
Proof.
  intros lv sg t Hf.
  destruct (params_set_keeps lv sg t) as (_ & _ & _ & _ & K5 & _ & K7 & K8 & K9 & _ & _).
  assert (Ka : ls_matchavail (d_ls (params_set lv sg t)) = ls_matchavail (d_ls t)).
  { unfold params_set. cbv zeta.
    destruct (negb _); [destruct (_ && _); [destruct (Z.eqb _ 1)|]|]; unfold slide_hash, clear_hash; reflexivity. }
  unfold lf_fresh. rewrite K5, K7, K8, K9, Ka. exact Hf.
Qed.

Lemma fresh_init : forall g w, lf_fresh (deflate_reset g w).
Proof. intros g w _. split; [reflexivity|]. split; reflexivity. Qed.

(** The init facts of F1 / F2 (RtParamsFacts): tr_init zeroes matches; lm_init sets prevlen = MIN_MATCH - 1. *)
Lemma m0_init : forall g w, rt_m0 (deflate_reset g w).
Proof. intros g w _. reflexivity. Qed.

Lemma pl_init : forall g w, rt_pl (deflate_reset g w).
Proof.
  intros g w. assert (Ep : ls_prevlen (d_ls (deflate_reset g w)) = MIN_MATCH - 1) by reflexivity.
  unfold rt_pl, SPl. rewrite Ep. unfold MIN_MATCH. split; intros _; lia.
Qed.

