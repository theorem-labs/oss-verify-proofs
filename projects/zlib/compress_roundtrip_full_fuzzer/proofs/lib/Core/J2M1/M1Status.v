(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): the compression functions never write [status] (deflate.c: only deflate() itself
   does). deflate_slow / deflate_fast are built from setD_ls / setD_ts / setD_strm and flush_pending, none of which
   touches it; so a need_more return leaves the session in BUSY_STATE. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv Core.SwArmPre Core.DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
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

Ltac st_body H :=
  cbv zeta in H;
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c; cbv beta iota in H
  | (match ?m with (_, _) => _ end) = _ =>
      let E := fresh "E" in destruct m as [[?|] ?] eqn:E; cbv beta iota in H;
      apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst
  end.

(** One let of a body at a time ([LetStep.keep_lets]): each state keeps [d_status], every other value is forgotten. *)
Local Definition st_is (n : Z) (s : DSt) : Prop := d_status s = n.
Local Definition st_is_step (n : Z) (r : DsStep) : Prop :=
  match r with DsCont s | DsRet _ s | DsBreak s => st_is n s end.
Local Lemma st_is_fbo : forall n l s, st_is n s -> st_is n (flush_block_only l s).
Proof. intros n l s H. unfold st_is. rewrite fbo_status. exact H. Qed.
Local Ltac st_lets n :=
  LetStep.keep_lets ltac:(fun v => lazymatch type of v with DSt => constr:(st_is n) | _ => constr:(True) end)
    ltac:(idtac;
      repeat match goal with |- st_is_step _ (match flush_block 0 ?x with _ => _ end) =>
        let E := fresh "E" in destruct (flush_block 0 x) as [[?|] ?] eqn:E;
        apply (f_equal snd) in E; rewrite fb_snd in E; cbn [snd] in E; subst end;
      match goal with K : st_is n _ |- _ => first [exact K | exact (st_is_fbo _ _ _ K)] end).

Local Lemma ds_body_st_is : forall f p, st_is_step (d_status p) (ds_body f p).
Proof.
  intros f p. assert (K0 : st_is (d_status p) p) by reflexivity. cbv beta delta [ds_body]. st_lets (d_status p).
Qed.

Local Lemma df_body_st_is : forall f p, st_is_step (d_status p) (df_body f p).
Proof.
  intros f p. assert (K0 : st_is (d_status p) p) by reflexivity. cbv beta delta [df_body]. st_lets (d_status p).
Qed.

Lemma ds_body_status_c : forall f p s', ds_body f p = DsCont s' -> d_status s' = d_status p.
Proof. intros f p s' H. pose proof (ds_body_st_is f p) as K. rewrite H in K. exact K. Qed.

Lemma ds_body_status_r : forall f p bs s', ds_body f p = DsRet bs s' -> d_status s' = d_status p.
Proof. intros f p bs s' H. pose proof (ds_body_st_is f p) as K. rewrite H in K. exact K. Qed.

Lemma df_body_status_c : forall f p s', df_body f p = DsCont s' -> d_status s' = d_status p.
Proof. intros f p s' H. pose proof (df_body_st_is f p) as K. rewrite H in K. exact K. Qed.

Lemma df_body_status_r : forall f p bs s', df_body f p = DsRet bs s' -> d_status s' = d_status p.
Proof. intros f p bs s' H. pose proof (df_body_st_is f p) as K. rewrite H in K. exact K. Qed.
