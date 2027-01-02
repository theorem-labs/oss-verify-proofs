(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsPlW — the walks behind F2 (RtParamsPl): prevlen / matchlen frames, the four functions that never write
      prev_length, and deflate_slow's [SPl] after every trip (            ,           ; split from RtParamsPl so the
      slow part builds once).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.RtParamsFacts.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Frames of prevlen / matchlen                                         *)
(* ========================================================================== *)

Lemma ls_fp : forall s, d_ls (flush_pending s) = d_ls s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma ls_fbo : forall last s, d_ls (flush_block_only last s) = setL_blockstart (ls_strstart (d_ls s)) (d_ls s).
Proof. intros last s. unfold flush_block_only. cbv zeta. rewrite ls_fp. reflexivity. Qed.

Lemma pm_fb : forall last s o s', flush_block last s = (o, s') ->
  ls_prevlen (d_ls s') = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s).
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as _ <-;
    rewrite ls_fbo; split; reflexivity.
Qed.

Lemma pl_is : forall g p l, ls_prevlen (snd (insert_string g p l)) = ls_prevlen l.
Proof. reflexivity. Qed.
Lemma ml_is : forall g p l, ls_matchlen (snd (insert_string g p l)) = ls_matchlen l.
Proof. reflexivity. Qed.

Lemma pm_fw_insert : forall f g str l,
  ls_prevlen (fw_insert f g str l) = ls_prevlen l /\ ls_matchlen (fw_insert f g str l) = ls_matchlen l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [fw_insert]; [split; reflexivity|].
  destruct (Z.eqb (ls_insert l) 0); [split; reflexivity|]. cbv zeta.
  destruct (Z.ltb _ MIN_MATCH); [split; reflexivity|].
  match goal with |- context [fw_insert f g ?s ?l'] => destruct (IH g s l') as [A B] end.
  rewrite A, B. split; reflexivity.
Qed.

Lemma pm_fw_seed : forall g l, ls_prevlen (fw_seed g l) = ls_prevlen l /\ ls_matchlen (fw_seed g l) = ls_matchlen l.
Proof.
  intros g l. unfold fw_seed. destruct (Z.leb _ _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fw_insert ?k g ?s ?l'] => destruct (pm_fw_insert k g s l') as [A B] end.
  rewrite A, B. split; reflexivity.
Qed.

Lemma pm_fw_step : forall g w l st b l' st', fw_step g w l st = (b, l', st') ->
  ls_prevlen l' = ls_prevlen l /\ ls_matchlen l' = ls_matchlen l.
Proof.
  intros g w l st b l' st' E. unfold fw_step in E. cbv zeta in E.
  destruct (Z.leb (dg_w_size g + dg_max_dist g) (ls_strstart l));
    [destruct (Z.ltb _ (ls_insert _))|];
    (destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ <- _;
     [ unfold slide_hash; split; reflexivity
     | match goal with |- context [fw_seed g ?l0] => destruct (pm_fw_seed g l0) as [A B] end;
       rewrite A, B; unfold slide_hash; split; reflexivity ])
    || (destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ <- _;
        [ split; reflexivity
        | match goal with |- context [fw_seed g ?l0] => destruct (pm_fw_seed g l0) as [A B] end;
          rewrite A, B; split; reflexivity ]).
Qed.

Lemma pm_fw_loop : forall f g w l st,
  ls_prevlen (fst (fw_loop f g w l st)) = ls_prevlen l /\ ls_matchlen (fst (fw_loop f g w l st)) = ls_matchlen l.
Proof.
  induction f as [|f IH]; intros g w l st; cbn [fw_loop]; [split; reflexivity|].
  destruct (fw_step g w l st) as [[b l'] st'] eqn:E. destruct (pm_fw_step _ _ _ _ _ _ _ E) as [A B].
  destruct b; cbn [fst]; [split; assumption|].
  destruct (_ && _); cbn [fst]; [destruct (IH g w l' st') as [C D]; rewrite C, D; split; assumption | split; assumption].
Qed.

Lemma pm_fwh : forall l, ls_prevlen (fw_highwater l) = ls_prevlen l /\ ls_matchlen (fw_highwater l) = ls_matchlen l.
Proof.
  intros l. unfold fw_highwater.
  destruct (Z.ltb _ (ls_windowsize l)); [cbv zeta; destruct (Z.ltb _ _); [|destruct (Z.ltb _ _)]|];
    split; reflexivity.
Qed.

Lemma pl_fill : forall b s, ls_prevlen (d_ls (fill_if b s)) = ls_prevlen (d_ls s).
Proof.
  intros [] s; [|reflexivity]. unfold fill_if, fill_window. cbn [d_ls setD_ls setD_strm fst].
  rewrite (proj1 (pm_fwh _)). apply pm_fw_loop.
Qed.
Lemma ml_fill : forall b s, ls_matchlen (d_ls (fill_if b s)) = ls_matchlen (d_ls s).
Proof.
  intros [] s; [|reflexivity]. unfold fill_if, fill_window. cbn [d_ls setD_ls setD_strm fst].
  rewrite (proj2 (pm_fwh _)). apply pm_fw_loop.
Qed.

Lemma pl_df_insert : forall f g n l, ls_prevlen (df_insert f g n l) = ls_prevlen l.
Proof.
  induction f as [|f IH]; intros g n l; cbn [df_insert]; [reflexivity|]. cbv zeta.
  destruct (Z.eqb (n - 1) 0); [reflexivity|]. rewrite IH. reflexivity.
Qed.

(** Rewrite every prevlen / matchlen frame hypothesis into the goal. *)
Ltac pm_rw :=
  repeat match goal with
  | H : ls_prevlen (d_ls ?x) = _ |- context [ls_prevlen (d_ls ?x)] => rewrite H
  | H : ls_matchlen (d_ls ?x) = _ |- context [ls_matchlen (d_ls ?x)] => rewrite H
  end.

Ltac pm_split :=
  repeat match goal with
  | |- context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in
      let Ep := fresh "Ep" in let Em := fresh "Em" in
      destruct (flush_block a b) as [o s4] eqn:E; destruct (pm_fb _ _ _ _ E) as [Ep Em]; clear E; destruct o
  end.

Ltac pm_red :=
  rp_red; rewrite ?ls_fbo, ?ls_fp, ?pl_is, ?ml_is, ?pl_fill, ?ml_fill, ?pl_df_insert in *; rp_red.

Ltac sp_bool :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _) = false |- _ => apply andb_false_iff in H
  | H : (_ || _) = true |- _ => apply orb_true_iff in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

(**           walk a long let-chain without inlining it. [cbv beta delta [f]] keeps the lets (plain [unfold]
    inlines them all, and the copies make [pm_split] split every if many times over); [spd_float_lets] turns each
    let into a local definition; [spd_clear_aux] hides the bodies of the non-state ones, so the if conditions stay
    short names; [spd_sub_states] puts the state values back; [spd_res_split] splits only the ifs that stand in
    the way of the projection. *)
Local Ltac spd_float_lets :=
  repeat match goal with
  | |- context C [let x := ?v in @?b x] =>
      let y := fresh "y" in
      pose (y := v);
      let t := eval cbv beta in (b y) in
      let G := context C [t] in
      change G
  end.
Local Ltac spd_clear_aux :=
  repeat match goal with
  | y := _ : ?T |- _ =>
      lazymatch T with
      | DSt => fail
      | LSt => fail
      | (LSt * Z * bool)%type => fail
      | _ => clearbody y
      end
  end.
Local Ltac spd_sub_states :=
  repeat match goal with
  | y := _ : DSt |- _ => subst y
  | y := _ : LSt |- _ => subst y
  | y := _ : (LSt * Z * bool)%type |- _ => subst y
  end.
Local Ltac spd_res_split :=
  repeat (rp_red; rewrite ?ls_fp, ?ls_fbo;
          match goal with
          | |- context [ls_prevlen (if ?c then _ else _)] => destruct c
          | |- context [d_ls (if ?c then _ else _)] => destruct c
          | |- context [snd (if ?c then _ else _)] => destruct c
          | |- context [fst (if ?c then _ else _)] => destruct c
          end).

(* ========================================================================== *)
(** ** 2. deflate_fast / huff / rle / stored never write prev_length           *)
(* ========================================================================== *)

Ltac pl_close := pm_red; pm_rw; try reflexivity.

Lemma pl_df_body : forall flush s, ls_prevlen (d_ls (rp_st (df_body flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold df_body. cbv zeta. pm_split; pl_close. Qed.
Lemma pl_dr_body : forall flush s, ls_prevlen (d_ls (rp_st (dr_body flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold dr_body. cbv zeta. pm_split; pl_close. Qed.
Lemma pl_dh_body : forall flush s, ls_prevlen (d_ls (rp_st (dh_body flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold dh_body. cbv zeta. pm_split; pl_close. Qed.

Lemma pl_df_step : forall flush s, ls_prevlen (d_ls (rp_st (df_step flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold df_step, ds_fill. pm_split; cbn [rp_st]; rewrite ?pl_df_body, ?pl_fill; reflexivity. Qed.
Lemma pl_dr_step : forall flush s, ls_prevlen (d_ls (rp_st (dr_step flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold dr_step, dr_fill. pm_split; cbn [rp_st]; rewrite ?pl_dr_body, ?pl_fill; reflexivity. Qed.
Lemma pl_dh_step : forall flush s, ls_prevlen (d_ls (rp_st (dh_step flush s))) = ls_prevlen (d_ls s).
Proof. intros flush s. unfold dh_step, dh_fill. pm_split; cbn [rp_st]; rewrite ?pl_dh_body, ?pl_fill; reflexivity. Qed.

Lemma pl_df_loop : forall fuel flush s, ls_prevlen (d_ls (snd (df_loop fuel flush s))) = ls_prevlen (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [df_loop]; [reflexivity|].
  pose proof (pl_df_step flush s) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.
Lemma pl_dr_loop : forall fuel flush s, ls_prevlen (d_ls (snd (dr_loop fuel flush s))) = ls_prevlen (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dr_loop]; [reflexivity|].
  pose proof (pl_dr_step flush s) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.
Lemma pl_dh_loop : forall fuel flush s, ls_prevlen (d_ls (snd (dh_loop fuel flush s))) = ls_prevlen (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dh_loop]; [reflexivity|].
  pose proof (pl_dh_step flush s) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [rewrite IH|..]; exact H.
Qed.

(** The common tail keeps prevlen and matchlen. *)
Lemma pm_ds_tail : forall flush e si s,
  ls_prevlen (d_ls (snd (ds_tail flush e si s))) = ls_prevlen (d_ls s)
  /\ ls_matchlen (d_ls (snd (ds_tail flush e si s))) = ls_matchlen (d_ls s).
Proof. intros flush e si s. unfold ds_tail. cbv zeta. pm_split; pm_red; pm_rw; split; reflexivity. Qed.

Lemma pl_fast : forall flush s, ls_prevlen (d_ls (snd (deflate_fast flush s))) = ls_prevlen (d_ls s).
Proof.
  intros flush s. unfold deflate_fast. pose proof (pl_df_loop (ds_fuel s) flush s) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite (proj1 (pm_ds_tail _ _ _ _))];
    exact H.
Qed.
Lemma pl_rle : forall flush s, ls_prevlen (d_ls (snd (deflate_rle flush s))) = ls_prevlen (d_ls s).
Proof.
  intros flush s. unfold deflate_rle. pose proof (pl_dr_loop (ds_fuel s) flush s) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite (proj1 (pm_ds_tail _ _ _ _))];
    exact H.
Qed.
Lemma pl_huff : forall flush s, ls_prevlen (d_ls (snd (deflate_huff flush s))) = ls_prevlen (d_ls s).
Proof.
  intros flush s. unfold deflate_huff. pose proof (pl_dh_loop (ds_fuel s) flush s) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [|rewrite (proj1 (pm_ds_tail _ _ _ _))];
    exact H.
Qed.

Lemma pl_dst_step : forall flush mb s, ls_prevlen (d_ls (snd (dst_step flush mb s))) = ls_prevlen (d_ls s).
Proof. intros flush mb s. unfold dst_step. cbv zeta. pm_split; pl_close. Qed.
Lemma pl_dst_loop : forall fuel flush mb s, ls_prevlen (d_ls (snd (dst_loop fuel flush mb s))) = ls_prevlen (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [reflexivity|].
  pose proof (pl_dst_step flush mb s) as H.
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in H |- *; [exact H|].
  destruct (Z.eqb last 0); cbn [snd]; [rewrite IH|]; exact H.
Qed.
Lemma pl_dst_win : forall g used s, ls_prevlen (d_ls (dst_win_update g used s)) = ls_prevlen (d_ls s).
Proof. intros g used s. unfold dst_win_update. cbv zeta. pm_split; pl_close. Qed.
Lemma pl_dst_hw : forall s, ls_prevlen (d_ls (dst_highwater s)) = ls_prevlen (d_ls s).
Proof. intros s. unfold dst_highwater. destruct (Z.ltb _ _); reflexivity. Qed.
Lemma pl_dst_tail : forall flush g s, ls_prevlen (d_ls (snd (dst_tail flush g s))) = ls_prevlen (d_ls s).
Proof.
  intros flush g s. cbv beta delta [dst_tail].
  spd_float_lets. spd_clear_aux. spd_sub_states. spd_res_split.
  all: (rp_red; rewrite ?ls_fp, ?ls_fbo; reflexivity).
Qed.
Lemma pl_stored : forall flush s, ls_prevlen (d_ls (snd (deflate_stored flush s))) = ls_prevlen (d_ls s).
Proof.
  intros flush s. unfold deflate_stored. cbv zeta.
  destruct (negb _); cbn [snd]; rewrite ?pl_dst_tail, pl_dst_hw, pl_dst_win, pl_dst_loop; reflexivity.
Qed.

(* ========================================================================== *)
(** ** 3. deflate_slow ends every trip in SPl                                  *)
(* ========================================================================== *)

Lemma ds_insert_pl0 : forall k g mi l, 1 <= ls_prevlen l <= Z.of_nat k -> ls_prevlen (ds_insert k g mi l) = 0.
Proof.
  induction k as [|k IH]; intros g mi l H; [cbn [Z.of_nat] in H; lia|].
  cbn [ds_insert]. cbv zeta.
  destruct (Z.leb _ mi);
    match goal with |- context [setL_prevlen (ls_prevlen ?X - 1) ?X] =>
      assert (PX : ls_prevlen X = ls_prevlen l) by reflexivity end;
    cbn [ls_prevlen setL_prevlen]; rewrite PX;
    (destruct (Z.eqb_spec (ls_prevlen l - 1) 0) as [E|E]; [exact E|]);
    apply IH; cbn [ls_prevlen setL_prevlen]; lia.
Qed.

Lemma sp_ds_body : forall flush s, SPl (d_ls (rp_st (ds_body flush s))).
Proof.
  intros flush s. unfold ds_body. cbv zeta.
  (*           only the final value of the match state matters; hide how it was built (89 s at Qed before). *)
  match goal with |- context [setD_ls ?L s] => generalize L; intros l2 end.
  pm_split; unfold SPl; pm_red; pm_rw; sp_bool;
    try (match goal with |- context [ls_prevlen (ds_insert ?k ?g ?mi ?l)] =>
           rewrite (ds_insert_pl0 k g mi l) by (rp_red; unfold MIN_MATCH in *; lia) end);
    unfold MIN_MATCH in *; lia.
Qed.

Lemma sp_ds_step : forall flush s, SPl (d_ls s) -> SPl (d_ls (rp_st (ds_step flush s))).
Proof.
  intros flush s H. unfold ds_step, ds_fill. pm_split; cbn [rp_st];
    first [ apply sp_ds_body | unfold SPl in *; rewrite pl_fill, ml_fill; exact H ].
Qed.

Lemma sp_ds_loop : forall fuel flush s, SPl (d_ls s) -> SPl (d_ls (snd (ds_loop fuel flush s))).
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [ds_loop]; [exact H0|].
  pose proof (sp_ds_step flush s H0) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.

Lemma sp_slow : forall flush s, SPl (d_ls s) -> SPl (d_ls (snd (deflate_slow flush s))).
Proof.
  intros flush s H0. unfold deflate_slow. pose proof (sp_ds_loop (ds_fuel s) flush s H0) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H|].
  unfold SPl in *. destruct (pm_ds_tail flush true true s') as [A B]. rewrite A, B. exact H.
Qed.

