(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): M1Status lifted to the trip, the loop, the tail and the two compression functions:
   a slow or fast call leaves [status] as it found it. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Status Core.J2M1.M1SlowNF
  Core.J2M1.M1Calls.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition st_of (r : DsStep) : DSt := match r with DsCont s | DsRet _ s | DsBreak s => s end.

Ltac st_close2 :=
  rewrite ?fbo_status, ?fp_status;
  cbn [d_status setD_ls setD_ts setD_strm setD_lastflush];
  repeat match goal with
  | |- context [d_status (if ?c then _ else _)] => destruct c
  end;
  rewrite ?fbo_status, ?fp_status; cbn [d_status setD_ls setD_ts setD_strm]; try reflexivity.

Lemma ds_step_status : forall f s, d_status (st_of (ds_step f s)) = d_status s.
Proof.
  intros f s. unfold ds_step.
  destruct (_ && _ && _); [cbn [st_of]; apply fill_status|].
  destruct (_ && _); [cbn [st_of]; apply fill_status|].
  rewrite <- (fill_status s).
  destruct (ds_body f (ds_fill s)) as [s'|bs s'|s'] eqn:E; cbn [st_of].
  - exact (ds_body_status_c _ _ _ E).
  - exact (ds_body_status_r _ _ _ _ E).
  - exfalso. exact (ds_body_not_break _ _ _ E).
Qed.

Lemma df_step_status : forall f s, d_status (st_of (df_step f s)) = d_status s.
Proof.
  intros f s. unfold df_step.
  destruct (_ && _ && _); [cbn [st_of]; apply fill_status|].
  destruct (_ && _); [cbn [st_of]; apply fill_status|].
  rewrite <- (fill_status s).
  destruct (df_body f (ds_fill s)) as [s'|bs s'|s'] eqn:E; cbn [st_of].
  - exact (df_body_status_c _ _ _ E).
  - exact (df_body_status_r _ _ _ _ E).
  - exfalso. exact (df_body_not_break _ _ _ E).
Qed.

Lemma ds_loop_status : forall fuel f s ob s', ds_loop fuel f s = (ob, s') -> d_status s' = d_status s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [ds_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (ds_step_status f s) as Hs.
    destruct (ds_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma df_loop_status : forall fuel f s ob s', df_loop fuel f s = (ob, s') -> d_status s' = d_status s.
Proof.
  induction fuel as [|n IH]; intros f s ob s' H; cbn [df_loop] in H.
  - injection H as _ <-. reflexivity.
  - pose proof (df_step_status f s) as Hs.
    destruct (df_step f s) as [s1|bs s1|s1]; cbn [st_of] in Hs.
    + rewrite (IH _ _ _ _ H). exact Hs.
    + injection H as _ <-. exact Hs.
    + injection H as _ <-. exact Hs.
Qed.

Lemma ds_tail_status : forall f e i s bs s', ds_tail f e i s = (bs, s') -> d_status s' = d_status s.
Proof.
  intros f e i s bs s' H. unfold ds_tail in H. cbv zeta in H.
  destruct (Z.eqb f Z_FINISH).
  - destruct (flush_block 1 _) as [[b|] s3] eqn:E; injection H as _ <-;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; st_close2.
  - destruct (negb _).
    + destruct (flush_block 0 _) as [[b|] s3] eqn:E; injection H as _ <-;
        apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst; st_close2.
    + injection H as _ <-. st_close2.
Qed.

Lemma deflate_slow_status : forall f s bs s', deflate_slow f s = (bs, s') -> d_status s' = d_status s.
Proof.
  intros f s bs s' H. unfold deflate_slow in H.
  destruct (ds_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (ds_loop_status _ _ _ _ _ E).
  - rewrite (ds_tail_status _ _ _ _ _ _ H). exact (ds_loop_status _ _ _ _ _ E).
Qed.

Lemma deflate_fast_status : forall f s bs s', deflate_fast f s = (bs, s') -> d_status s' = d_status s.
Proof.
  intros f s bs s' H. unfold deflate_fast in H.
  destruct (df_loop (ds_fuel s) f s) as [[b|] s1] eqn:E.
  - injection H as _ <-. exact (df_loop_status _ _ _ _ _ E).
  - rewrite (ds_tail_status _ _ _ _ _ _ H). exact (df_loop_status _ _ _ _ _ E).
Qed.
