(*         (J2-M1,           ): the compression functions never write [status] (deflate.c: only deflate() itself
   does). deflate_slow / deflate_fast are built from setD_ls / setD_ts / setD_strm and flush_pending, none of which
   touches it; so a need_more return leaves the session in BUSY_STATE. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Chunk ZBitsOut BwStream Deflate Trees CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwEv SwArmPre DfArm.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma fb_snd : forall l s, snd (flush_block l s) = flush_block_only l s.
Proof. intros l s. unfold flush_block. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fp_status : forall s, d_status (flush_pending s) = d_status s.
Proof. intros s. destruct (flush_pending_frame s) as (_ & _ & _ & E & _). exact E. Qed.

Lemma fbo_status : forall l s, d_status (flush_block_only l s) = d_status s.
Proof. intros l s. unfold flush_block_only. cbv zeta. rewrite fp_status. reflexivity. Qed.

Lemma fill_status : forall s, d_status (ds_fill s) = d_status s.
Proof. intros s. unfold ds_fill, fill_if. destruct (ds_need s); reflexivity. Qed.

Ltac st_close :=
  cbn [d_status setD_ls setD_ts setD_strm setD_lastflush];
  repeat match goal with
  | |- context [d_status (if ?c then _ else _)] => destruct c
  end;
  rewrite ?fbo_status, ?fp_status; cbn [d_status setD_ls setD_ts setD_strm]; try reflexivity.

Ltac st_body H :=
  cbv zeta in H;
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ =>
      let E := fresh "E" in destruct m as [[?|] ?] eqn:E; cbv beta iota in H;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst
  end.

Lemma ds_body_status_c : forall f p s', ds_body f p = DsCont s' -> d_status s' = d_status p.
Proof. intros f p s' H. rewrite ds_body_shape in H. st_body H; try discriminate H; injection H as <-; st_close. Qed.

Lemma ds_body_status_r : forall f p bs s', ds_body f p = DsRet bs s' -> d_status s' = d_status p.
Proof. intros f p bs s' H. rewrite ds_body_shape in H. st_body H; try discriminate H; injection H as _ <-; st_close. Qed.

Lemma df_body_status_c : forall f p s', df_body f p = DsCont s' -> d_status s' = d_status p.
Proof. intros f p s' H. rewrite df_body_shape in H. st_body H; try discriminate H; injection H as <-; st_close. Qed.

Lemma df_body_status_r : forall f p bs s', df_body f p = DsRet bs s' -> d_status s' = d_status p.
Proof. intros f p bs s' H. rewrite df_body_shape in H. st_body H; try discriminate H; injection H as _ <-; st_close. Qed.
