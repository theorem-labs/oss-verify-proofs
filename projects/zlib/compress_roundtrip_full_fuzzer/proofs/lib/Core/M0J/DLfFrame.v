(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DLfFrame — the compression functions never write [last_flush] (              ,           , NEW; for (c)).

           's J2M1 M1Status / M1Status2 / M1HuffCalls / M1RleCalls and g-residue's D4dCall SW proofs, cloned with
    [d_status] read as [d_lastflush]: deflate_slow / fast / huff / rle / stored are built from setD_ls / setD_ts /
    setD_strm and flush_pending, none of which touches it (deflate.c: only deflate() itself does).
    [dispatch_lf]: the dispatch leaves [last_flush] as it found it.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv
  Core.SwArmPre Core.DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Status Core.J2M1.M1SlowNF
  Core.J2M1.M1Calls Core.J2M1.M1Status2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M1.M1RleCalls Core.J2M1.M1HuffCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The primitives (M1Status) *)

Lemma fp_lf : forall s, d_lastflush (flush_pending s) = d_lastflush s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fbo_lf : forall l s, d_lastflush (flush_block_only l s) = d_lastflush s.
Proof. intros l s. unfold flush_block_only. cbv zeta. rewrite fp_lf. reflexivity. Qed.

Lemma fill_lf : forall s, d_lastflush (ds_fill s) = d_lastflush s.
Proof. intros s. unfold ds_fill, fill_if. destruct (ds_need s); reflexivity. Qed.

Ltac lf_close :=
  cbn [d_lastflush setD_ls setD_ts setD_strm];
  repeat match goal with
  | |- context [d_lastflush (if ?c then _ else _)] => destruct c
  end;
  rewrite ?fbo_lf, ?fp_lf; cbn [d_lastflush setD_ls setD_ts setD_strm]; try reflexivity.

Ltac lf_body H :=
  cbv zeta in H;
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ =>
      let E := fresh "E" in destruct m as [[?|] ?] eqn:E; cbv beta iota in H;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst
  end.

Lemma ds_body_lf_c : forall f p s', ds_body f p = DsCont s' -> d_lastflush s' = d_lastflush p.
Proof. intros f p s' H. rewrite ds_body_shape in H. lf_body H; try discriminate H; injection H as <-; lf_close. Qed.

Lemma ds_body_lf_r : forall f p bs s', ds_body f p = DsRet bs s' -> d_lastflush s' = d_lastflush p.
Proof. intros f p bs s' H. rewrite ds_body_shape in H. lf_body H; try discriminate H; injection H as _ <-; lf_close. Qed.

(** One let of a body at a time ([LetStep.keep_lets]): each state keeps [d_lastflush], every other value is
    forgotten. *)
Local Definition LF (n : Z) (s : DSt) : Prop := d_lastflush s = n.
Local Definition LF_snd (n : Z) (r : BlockState * DSt) : Prop := LF n (snd r).
Local Definition LF_step (n : Z) (r : DsStep) : Prop :=
  match r with DsCont s | DsRet _ s | DsBreak s => LF n s end.
Lemma LF_fbo : forall n l s, LF n s -> LF n (flush_block_only l s).
Proof. intros n l s H. unfold LF. rewrite fbo_lf. exact H. Qed.
Lemma LF_fp : forall n s, LF n s -> LF n (flush_pending s).
Proof. intros n s H. unfold LF. rewrite fp_lf. exact H. Qed.
Ltac lf_lets n :=
  LetStep.keep_lets ltac:(fun v => lazymatch type of v with DSt => constr:(LF n) | _ => constr:(True) end)
    ltac:(idtac;
      repeat match goal with |- LF_step _ (match flush_block 0 ?x with _ => _ end) =>
        let E := fresh "E" in destruct (flush_block 0 x) as [[?|] ?] eqn:E;
        apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst end;
      match goal with K : LF n _ |- _ => first [exact K | exact (LF_fbo _ _ _ K) | exact (LF_fp _ _ K)] end).

Lemma df_body_lf : forall f p, LF_step (d_lastflush p) (df_body f p).
Proof.
  intros f p. assert (S0 : LF (d_lastflush p) p) by reflexivity.
  cbv beta delta [df_body]. lf_lets (d_lastflush p).
Qed.
Lemma df_body_lf_c : forall f p s', df_body f p = DsCont s' -> d_lastflush s' = d_lastflush p.
Proof. intros f p s' H. pose proof (df_body_lf f p) as K. rewrite H in K. exact K. Qed.

Lemma df_body_lf_r : forall f p bs s', df_body f p = DsRet bs s' -> d_lastflush s' = d_lastflush p.
Proof. intros f p bs s' H. pose proof (df_body_lf f p) as K. rewrite H in K. exact K. Qed.

(** ** 2. slow and fast (M1Status2) *)

Ltac lf_close2 :=
  rewrite ?fbo_lf, ?fp_lf;
  cbn [d_lastflush setD_ls setD_ts setD_strm];
  repeat match goal with
  | |- context [d_lastflush (if ?c then _ else _)] => destruct c
  end;
  rewrite ?fbo_lf, ?fp_lf; cbn [d_lastflush setD_ls setD_ts setD_strm]; try reflexivity.

Lemma ds_step_lf : forall f s, d_lastflush (st_of (ds_step f s)) = d_lastflush s.
Proof.
  intros f s. unfold ds_step.
  destruct (_ && _ && _); [cbn [st_of]; apply fill_lf|].
  destruct (_ && _); [cbn [st_of]; apply fill_lf|].
  rewrite <- (fill_lf s).
  destruct (ds_body f (ds_fill s)) as [s'|bs s'|s'] eqn:E; cbn [st_of].
  - exact (ds_body_lf_c _ _ _ E).
  - exact (ds_body_lf_r _ _ _ _ E).
  - exfalso. exact (ds_body_not_break _ _ _ E).
Qed.

Lemma df_step_lf : forall f s, d_lastflush (st_of (df_step f s)) = d_lastflush s.
Proof.
  intros f s. unfold df_step.
  destruct (_ && _ && _); [cbn [st_of]; apply fill_lf|].
  destruct (_ && _); [cbn [st_of]; apply fill_lf|].
  rewrite <- (fill_lf s).
  destruct (df_body f (ds_fill s)) as [s'|bs s'|s'] eqn:E; cbn [st_of].
  - exact (df_body_lf_c _ _ _ E).
  - exact (df_body_lf_r _ _ _ _ E).
  - exfalso. exact (df_body_not_break _ _ _ E).
Qed.

Lemma ds_loop_lf : forall fuel f s ob s', ds_loop fuel f s = (ob, s') -> d_lastflush s' = d_lastflush s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [ds_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (ds_step_lf f s) as Hs.
    destruct (ds_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma df_loop_lf : forall fuel f s ob s', df_loop fuel f s = (ob, s') -> d_lastflush s' = d_lastflush s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [df_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (df_step_lf f s) as Hs.
    destruct (df_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma ds_tail_lf : forall f e i s bs s', ds_tail f e i s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f e i s bs s' H. unfold ds_tail in H. cbv zeta in H.
  destruct (Z.eqb f Z_FINISH).
  - destruct (flush_block 1 _) as [[b|] s3] eqn:E; injection H as _ <-;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; lf_close2.
  - destruct (negb _).
    + destruct (flush_block 0 _) as [[b|] s3] eqn:E; injection H as _ <-;
        apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; lf_close2.
    + injection H as _ <-. lf_close2.
Qed.

Lemma deflate_slow_lf : forall f s bs s', deflate_slow f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' H. unfold deflate_slow in H.
  destruct (ds_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (ds_loop_lf _ _ _ _ _ E).
  - rewrite (ds_tail_lf _ _ _ _ _ _ H). exact (ds_loop_lf _ _ _ _ _ E).
Qed.

Lemma deflate_fast_lf : forall f s bs s', deflate_fast f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' H. unfold deflate_fast in H.
  destruct (df_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (df_loop_lf _ _ _ _ _ E).
  - rewrite (ds_tail_lf _ _ _ _ _ _ H). exact (df_loop_lf _ _ _ _ _ E).
Qed.

(** ** 3. huff (M1HuffCalls) *)

Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.J2M1.M1HuffCalls.

Lemma dh_fill_lf : forall s, d_lastflush (dh_fill s) = d_lastflush s.
Proof. intros s. unfold dh_fill, fill_if. destruct (dh_need s); reflexivity. Qed.

Lemma dh_body_lf : forall f p, d_lastflush (st_of (dh_body f p)) = d_lastflush p.
Proof.
  intros f p. unfold dh_body. cbv zeta.
  destruct (fst _).
  - destruct (flush_block 0 _) as [[b|] s4] eqn:E; cbn [st_of];
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; lf_close2.
  - cbn [st_of]. lf_close2.
Qed.

Lemma dh_step_lf : forall f s, d_lastflush (st_of (dh_step f s)) = d_lastflush s.
Proof.
  intros f s. unfold dh_step.
  destruct (_ && _).
  - destruct (Z.eqb f Z_NO_FLUSH); cbn [st_of]; apply dh_fill_lf.
  - rewrite <- (dh_fill_lf s). apply dh_body_lf.
Qed.

Lemma dh_loop_lf : forall fuel f s ob s', dh_loop fuel f s = (ob, s') -> d_lastflush s' = d_lastflush s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [dh_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (dh_step_lf f s) as Hs.
    destruct (dh_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma deflate_huff_lf : forall f s bs s', deflate_huff f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' H. unfold deflate_huff in H.
  destruct (dh_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (dh_loop_lf _ _ _ _ _ E).
  - rewrite (ds_tail_lf _ _ _ _ _ _ H). exact (dh_loop_lf _ _ _ _ _ E).
Qed.

(** ** 4. rle (M1RleCalls) *)

Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.J2M1.M1RleCalls.

Lemma dr_fill_lf : forall s, d_lastflush (dr_fill s) = d_lastflush s.
Proof. intros s. unfold dr_fill, fill_if. destruct (dr_need s); reflexivity. Qed.

Lemma dr_body_lf : forall f p, d_lastflush (st_of (dr_body f p)) = d_lastflush p.
Proof.
  intros f p. unfold dr_body. cbv zeta.
  repeat match goal with
  | |- context [st_of (if ?c then _ else _)] => destruct c
  | |- context [st_of (match flush_block 0 ?x with _ => _ end)] =>
      let E := fresh "E" in
      destruct (flush_block 0 x) as [[?|] ?] eqn:E;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst
  end; cbn [st_of]; lf_close2.
Qed.

Lemma dr_step_lf : forall f s, d_lastflush (st_of (dr_step f s)) = d_lastflush s.
Proof.
  intros f s. unfold dr_step.
  destruct (_ && _ && _); [cbn [st_of]; apply dr_fill_lf|].
  destruct (_ && _); [cbn [st_of]; apply dr_fill_lf|].
  rewrite <- (dr_fill_lf s). apply dr_body_lf.
Qed.

Lemma dr_loop_lf : forall fuel f s ob s', dr_loop fuel f s = (ob, s') -> d_lastflush s' = d_lastflush s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [dr_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (dr_step_lf f s) as Hs.
    destruct (dr_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma deflate_rle_lf : forall f s bs s', deflate_rle f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' H. unfold deflate_rle in H.
  destruct (dr_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (dr_loop_lf _ _ _ _ _ E).
  - rewrite (ds_tail_lf _ _ _ _ _ _ H). exact (dr_loop_lf _ _ _ _ _ E).
Qed.

(** ** 5. stored (D4dCall's SW proofs) *)

Ltac lf_close3 :=
  repeat (cbn [d_lastflush setD_ls setD_ts setD_strm fst snd]; rewrite ?fp_lf);
  try reflexivity.

Lemma dst_step_lf : forall f mb s, d_lastflush (snd (dst_step f mb s)) = d_lastflush s.
Proof.
  intros f mb s. unfold dst_step. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [snd]; lf_close3.
Qed.

Lemma dst_loop_lf : forall n f mb s, d_lastflush (snd (dst_loop n f mb s)) = d_lastflush s.
Proof.
  induction n as [|n IH]; intros f mb s; cbn [dst_loop]; [reflexivity|].
  pose proof (dst_step_lf f mb s) as S1.
  destruct (dst_step f mb s) as [[brk l] s1]. cbn [snd] in S1.
  destruct brk; [cbn [snd]; exact S1|].
  destruct (Z.eqb l 0); [|cbn [snd]; exact S1].
  rewrite (IH f mb s1). exact S1.
Qed.

Lemma dst_win_lf : forall g used s, d_lastflush (dst_highwater (dst_win_update g used s)) = d_lastflush s.
Proof.
  intros g used s. unfold dst_highwater, dst_win_update. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; lf_close3.
Qed.

Lemma dst_tail_lf : forall f g s, d_lastflush (snd (dst_tail f g s)) = d_lastflush s.
Proof.
  intros f g s. change (LF_snd (d_lastflush s) (dst_tail f g s)).
  assert (S0 : LF (d_lastflush s) s) by reflexivity.
  cbv beta delta [dst_tail]. lf_lets (d_lastflush s).
Qed.

Lemma deflate_stored_lf : forall f s bs s', deflate_stored f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' E. unfold deflate_stored in E. cbv zeta in E.
  pose proof (dst_loop_lf (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f
                (zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) s) as S1.
  destruct (dst_loop _ f _ s) as [last0 s1]. cbn [fst snd] in E, S1.
  pose proof (dst_win_lf (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1) as S3.
  destruct (negb (last0 =? 0)).
  - injection E as _ <-. congruence.
  - pose proof (dst_tail_lf f (d_cfg s)
                  (dst_highwater (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1)))
      as S4.
    rewrite E in S4. cbn [snd] in S4. congruence.
Qed.

(** ** 6. dispatch *)

Theorem dispatch_lf : forall f s bs s', dispatch f s = (bs, s') -> d_lastflush s' = d_lastflush s.
Proof.
  intros f s bs s' E. unfold dispatch in E. cbv zeta in E.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [exact (deflate_stored_lf _ _ _ _ E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (deflate_huff_lf _ _ _ _ E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (deflate_rle_lf _ _ _ _ E)|].
  destruct (cfg_func (dg_level (d_cfg s))).
  - exact (deflate_stored_lf _ _ _ _ E).
  - exact (deflate_fast_lf _ _ _ _ E).
  - exact (deflate_slow_lf _ _ _ _ E).
Qed.
