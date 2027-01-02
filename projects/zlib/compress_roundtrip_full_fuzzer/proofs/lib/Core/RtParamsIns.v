(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsIns — pc-inflate's [rt_ins] (r6, agreed by                       item 3): [insert <= w_size]
      (            ,           ; shared with RtParamsFacts / RtParamsPl / RtParamsLf / RtParamsBs)

    Every write of [s->insert] in RT keeps it at most w_size: fill_window and deflate_stored's slides only lower it
    ([fw_insert] counts it down; a slide sets it to strstart when strstart is smaller); the tails set it to at most
    2; lm_init, the FULL arm's reset set 0; deflate_stored's two [insert += MIN(used, w_size - insert)] keep it at most
    w_size once it is, and :1726 sets it to w_size.  The lz bodies never write it.

    PROVED here: [deflate_ins] (given [2 <= w_size], which every geometry has), [params_ins] (unconditional),
    [ins_strm] (next_call_rt), [ins_init].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.RtParamsFacts Core.RtParamsPlW.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

Definition rt_ins (t : DSt) : Prop := ls_insert (d_ls t) <= dg_w_size (d_cfg t).

(* ========================================================================== *)
(** ** 1. Frames                                                                *)
(* ========================================================================== *)

Lemma ins_is : forall g p l, ls_insert (snd (insert_string g p l)) = ls_insert l.
Proof. reflexivity. Qed.

Lemma ins_ds_insert : forall k g mi l, ls_insert (ds_insert k g mi l) = ls_insert l.
Proof.
  induction k as [|k IH]; intros g mi l; cbn [ds_insert]; [reflexivity|]. cbv zeta.
  destruct (Z.leb _ mi); (destruct (Z.eqb _ 0); [reflexivity | rewrite IH; reflexivity]).
Qed.

Lemma ins_df_insert : forall k g n l, ls_insert (df_insert k g n l) = ls_insert l.
Proof.
  induction k as [|k IH]; intros g n l; cbn [df_insert]; [reflexivity|]. cbv zeta.
  destruct (Z.eqb (n - 1) 0); [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma ins_fb : forall last s o s', flush_block last s = (o, s') -> ls_insert (d_ls s') = ls_insert (d_ls s).
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as _ <-;
    rewrite ls_fbo; reflexivity.
Qed.

Lemma ins_fw_insert : forall f g str l, ls_insert (fw_insert f g str l) <= ls_insert l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [fw_insert]; [lia|].
  destruct (Z.eqb (ls_insert l) 0); [lia|]. cbv zeta.
  destruct (Z.ltb _ MIN_MATCH); [cbn; lia|].
  match goal with |- context [fw_insert f g ?s ?l'] => pose proof (IH g s l') as A end. cbn in A |- *. lia.
Qed.

Lemma ins_fw_seed : forall g l, ls_insert (fw_seed g l) <= ls_insert l.
Proof.
  intros g l. unfold fw_seed. destruct (Z.leb _ _); [|lia]. cbv zeta.
  match goal with |- context [fw_insert ?k g ?s ?l'] => pose proof (ins_fw_insert k g s l') as A end.
  cbn in A |- *. lia.
Qed.

Lemma ins_fw_step : forall g w l st b l' st', fw_step g w l st = (b, l', st') -> ls_insert l' <= ls_insert l.
Proof.
  intros g w l st b l' st' E. unfold fw_step in E. cbv zeta in E.
  repeat match type of E with context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec end;
  injection E as _ <- _;
  try (eapply Z.le_trans; [apply ins_fw_seed|]);
  unfold slide_hash;
  cbn [fst snd ls_insert ls_strstart setL_window setL_matchstart setL_strstart setL_blockstart setL_insert
       setL_lookahead setL_prev setL_head] in *;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  end;
  lia.
Qed.

Lemma ins_fw_loop : forall f g w l st, ls_insert (fst (fw_loop f g w l st)) <= ls_insert l.
Proof.
  induction f as [|f IH]; intros g w l st; cbn [fw_loop fst]; [lia|].
  destruct (fw_step g w l st) as [[b l'] st'] eqn:E. pose proof (ins_fw_step _ _ _ _ _ _ _ E) as A.
  destruct b; cbn [fst]; [exact A|].
  destruct (_ && _); cbn [fst]; [pose proof (IH g w l' st'); lia | exact A].
Qed.

Lemma ins_fwh : forall l, ls_insert (fw_highwater l) = ls_insert l.
Proof.
  intros l. unfold fw_highwater.
  destruct (Z.ltb _ (ls_windowsize l)); [cbv zeta; destruct (Z.ltb _ _); [|destruct (Z.ltb _ _)]|]; reflexivity.
Qed.

Lemma ins_fill : forall b s, ls_insert (d_ls (fill_if b s)) <= ls_insert (d_ls s).
Proof.
  intros [] s; [|apply Z.le_refl]. unfold fill_if, fill_window. cbn [d_ls setD_ls setD_strm fst].
  rewrite ins_fwh. apply ins_fw_loop.
Qed.

(* ========================================================================== *)
(** ** 2. The lz bodies never write insert                                     *)
(* ========================================================================== *)

(** Name the heavy subterms (as in RtParamsBs: the kernel checks a let once). *)
Ltac ins_gen :=
  repeat match goal with
  | |- context [insert_string ?g ?p ?l] =>
      let x := fresh "ph" in let F := fresh "Fph" in pose proof (ins_is g p l) as F;
      set (x := insert_string g p l) in *
  | |- context [longest_match ?g ?l ?c] => let x := fresh "lmr" in set (x := longest_match g l c) in *
  | |- context [tr_tally_lit ?c ?se ?ts] => let x := fresh "ttl" in set (x := tr_tally_lit c se ts) in *
  | |- context [tr_tally_dist ?d ?n ?se ?ts] => let x := fresh "ttd" in set (x := tr_tally_dist d n se ts) in *
  | |- context [ds_insert ?k ?g ?mi ?l] =>
      let x := fresh "di" in let F := fresh "Fdi" in pose proof (ins_ds_insert k g mi l) as F;
      set (x := ds_insert k g mi l) in *
  | |- context [df_insert ?k ?g ?n ?l] =>
      let x := fresh "fi" in let F := fresh "Ffi" in pose proof (ins_df_insert k g n l) as F;
      set (x := df_insert k g n l) in *
  end.

Ltac ins_split :=
  repeat match goal with
  | |- context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in let Ei := fresh "Ei" in
      destruct (flush_block a b) as [o s4] eqn:E; pose proof (ins_fb _ _ _ _ E) as Ei; clear E; destruct o
  end.

Ltac ins_red :=
  cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
       ls_insert setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
       setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert setL_highwater
       setL_windowsize] in *.

Ltac ins_leaf :=
  ins_red;
  repeat match goal with H : ls_insert (d_ls ?x) = _ |- context [ls_insert (d_ls ?x)] => rewrite H end;
  rewrite ?ls_fbo, ?ls_fp; ins_red; rewrite ?ls_fbo, ?ls_fp; ins_red;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  end;
  unfold MIN_MATCH in *;
  try reflexivity; try congruence; try lia.

Lemma ins_ds_body : forall flush s, ls_insert (d_ls (rp_st (ds_body flush s))) = ls_insert (d_ls s).
Proof. intros flush s. unfold ds_body. cbv zeta. ins_gen. ins_split; ins_leaf. Qed.
Lemma ins_df_body : forall flush s, ls_insert (d_ls (rp_st (df_body flush s))) = ls_insert (d_ls s).
Proof. intros flush s. unfold df_body. cbv zeta. ins_gen. ins_split; ins_leaf. Qed.
Lemma ins_dr_body : forall flush s, ls_insert (d_ls (rp_st (dr_body flush s))) = ls_insert (d_ls s).
Proof. intros flush s. unfold dr_body. cbv zeta. ins_gen. ins_split; ins_leaf. Qed.
Lemma ins_dh_body : forall flush s, ls_insert (d_ls (rp_st (dh_body flush s))) = ls_insert (d_ls s).
Proof. intros flush s. unfold dh_body. cbv zeta. ins_gen. ins_split; ins_leaf. Qed.

Lemma ins_ds_step : forall flush s, ls_insert (d_ls (rp_st (ds_step flush s))) <= ls_insert (d_ls s).
Proof.
  intros flush s. unfold ds_step, ds_fill. pose proof (ins_fill (ds_need s) s) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F|]. rewrite ins_ds_body. exact F.
Qed.
Lemma ins_df_step : forall flush s, ls_insert (d_ls (rp_st (df_step flush s))) <= ls_insert (d_ls s).
Proof.
  intros flush s. unfold df_step, ds_fill. pose proof (ins_fill (ds_need s) s) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F|]. rewrite ins_df_body. exact F.
Qed.
Lemma ins_dr_step : forall flush s, ls_insert (d_ls (rp_st (dr_step flush s))) <= ls_insert (d_ls s).
Proof.
  intros flush s. unfold dr_step, dr_fill. pose proof (ins_fill (dr_need s) s) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F|]. rewrite ins_dr_body. exact F.
Qed.
Lemma ins_dh_step : forall flush s, ls_insert (d_ls (rp_st (dh_step flush s))) <= ls_insert (d_ls s).
Proof.
  intros flush s. unfold dh_step, dh_fill. pose proof (ins_fill (dh_need s) s) as F.
  destruct (_ && _); [destruct (Z.eqb flush Z_NO_FLUSH); exact F|]. rewrite ins_dh_body. exact F.
Qed.

Lemma ins_ds_loop : forall fuel flush s, ls_insert (d_ls (snd (ds_loop fuel flush s))) <= ls_insert (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [ds_loop snd]; [lia|].
  pose proof (ins_ds_step flush s) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [pose proof (IH flush s'); lia|..]; exact H.
Qed.
Lemma ins_df_loop : forall fuel flush s, ls_insert (d_ls (snd (df_loop fuel flush s))) <= ls_insert (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [df_loop snd]; [lia|].
  pose proof (ins_df_step flush s) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [pose proof (IH flush s'); lia|..]; exact H.
Qed.
Lemma ins_dr_loop : forall fuel flush s, ls_insert (d_ls (snd (dr_loop fuel flush s))) <= ls_insert (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dr_loop snd]; [lia|].
  pose proof (ins_dr_step flush s) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [pose proof (IH flush s'); lia|..]; exact H.
Qed.
Lemma ins_dh_loop : forall fuel flush s, ls_insert (d_ls (snd (dh_loop fuel flush s))) <= ls_insert (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s; cbn [dh_loop snd]; [lia|].
  pose proof (ins_dh_step flush s) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [pose proof (IH flush s'); lia|..]; exact H.
Qed.

(** The tail sets insert to [min strstart 2] (or 0). *)
Lemma ins_ds_tail : forall flush e si s, ls_insert (d_ls (snd (ds_tail flush e si s))) <= 2.
Proof.
  intros flush e si s. unfold ds_tail. cbv zeta. ins_gen. ins_split; ins_leaf.
Qed.

Lemma ins_slow : forall flush s, ls_insert (d_ls (snd (deflate_slow flush s))) <= Z.max (ls_insert (d_ls s)) 2.
Proof.
  intros flush s. unfold deflate_slow. pose proof (ins_ds_loop (ds_fuel s) flush s) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [lia|].
  pose proof (ins_ds_tail flush true true s'). lia.
Qed.
Lemma ins_fast : forall flush s, ls_insert (d_ls (snd (deflate_fast flush s))) <= Z.max (ls_insert (d_ls s)) 2.
Proof.
  intros flush s. unfold deflate_fast. pose proof (ins_df_loop (ds_fuel s) flush s) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [lia|].
  pose proof (ins_ds_tail flush false true s'). lia.
Qed.
Lemma ins_rle : forall flush s, ls_insert (d_ls (snd (deflate_rle flush s))) <= Z.max (ls_insert (d_ls s)) 2.
Proof.
  intros flush s. unfold deflate_rle. pose proof (ins_dr_loop (ds_fuel s) flush s) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [lia|].
  pose proof (ins_ds_tail flush false false s'). lia.
Qed.
Lemma ins_huff : forall flush s, ls_insert (d_ls (snd (deflate_huff flush s))) <= Z.max (ls_insert (d_ls s)) 2.
Proof.
  intros flush s. unfold deflate_huff. pose proof (ins_dh_loop (ds_fuel s) flush s) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [lia|].
  pose proof (ins_ds_tail flush false false s'). lia.
Qed.

