(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftC — W3, the RD half, part C: deflate_fast, deflate_rle and deflate_huff commute with the total_out
      shift (              ,           , NEW).  The walk of M0J.DShiftB, function by function.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LetStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.

(** The three bodies go one let at a time ([LetStep.lock_step]): the records stay folded, a let value on the shifted
    state is the shift of the value on the state, and the rest of the body sees a variable. *)
#[local] Hint Rewrite flush_block_sh flush_block_only_sh flush_pending_sh fill_if_sh read_buf_sh : shdb.
Local Ltac sh_side := autorewrite with shdb; reflexivity.
Local Ltac sh_walk d := lock_step (shift_out d) (shZ d) sh_side.

(** ** 1. deflate_fast *)

Lemma df_body_sh : forall d fl s, df_body fl (shift_out d s) = dsmap (shift_out d) (df_body fl s).
Proof. intros d fl s. cbv beta delta [df_body]. sh_walk d. Qed.

Ltac rw_df d :=
  first [ rw_base d | match goal with |- context [df_body ?f ?x] => rwH (df_body_sh d f x) end ].

Lemma df_step_sh : forall d fl s, df_step fl (shift_out d s) = dsmap (shift_out d) (df_step fl s).
Proof. intros d fl s. cbv delta [df_step ds_fill ds_need]. recnorm. walk rw_df d. all: finish. Qed.

Lemma df_loop_sh : forall d n fl s, df_loop n fl (shift_out d s) = pmap (shift_out d) (df_loop n fl s).
Proof.
  intros d n. induction n as [|n IH]; intros fl s; [reflexivity|].
  cbv [df_loop]. fold df_loop. rewrite df_step_sh.
  destruct (df_step fl s) as [s'|bs s'|s']; cbv [dsmap pmap fst snd]; [apply IH | reflexivity | reflexivity].
Qed.

Lemma deflate_fast_sh : forall d fl s, deflate_fast fl (shift_out d s) = pmap (shift_out d) (deflate_fast fl s).
Proof.
  intros d fl s. unfold deflate_fast. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite df_loop_sh.
  destruct (df_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail_sh].
Qed.

(** ** 2. deflate_rle *)

Lemma dr_body_sh : forall d fl s, dr_body fl (shift_out d s) = dsmap (shift_out d) (dr_body fl s).
Proof. intros d fl s. cbv beta delta [dr_body]. sh_walk d. Qed.

Ltac rw_dr d :=
  first [ rw_base d | match goal with |- context [dr_body ?f ?x] => rwH (dr_body_sh d f x) end ].

Lemma dr_step_sh : forall d fl s, dr_step fl (shift_out d s) = dsmap (shift_out d) (dr_step fl s).
Proof. intros d fl s. cbv delta [dr_step dr_fill dr_need]. recnorm. walk rw_dr d. all: finish. Qed.

Lemma dr_loop_sh : forall d n fl s, dr_loop n fl (shift_out d s) = pmap (shift_out d) (dr_loop n fl s).
Proof.
  intros d n. induction n as [|n IH]; intros fl s; [reflexivity|].
  cbv [dr_loop]. fold dr_loop. rewrite dr_step_sh.
  destruct (dr_step fl s) as [s'|bs s'|s']; cbv [dsmap pmap fst snd]; [apply IH | reflexivity | reflexivity].
Qed.

Lemma deflate_rle_sh : forall d fl s, deflate_rle fl (shift_out d s) = pmap (shift_out d) (deflate_rle fl s).
Proof.
  intros d fl s. unfold deflate_rle. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite dr_loop_sh.
  destruct (dr_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail_sh].
Qed.

(** ** 3. deflate_huff *)

Lemma dh_body_sh : forall d fl s, dh_body fl (shift_out d s) = dsmap (shift_out d) (dh_body fl s).
Proof. intros d fl s. cbv beta delta [dh_body]. sh_walk d. Qed.

Ltac rw_dh d :=
  first [ rw_base d | match goal with |- context [dh_body ?f ?x] => rwH (dh_body_sh d f x) end ].

Lemma dh_step_sh : forall d fl s, dh_step fl (shift_out d s) = dsmap (shift_out d) (dh_step fl s).
Proof. intros d fl s. cbv delta [dh_step dh_fill dh_need]. recnorm. walk rw_dh d. all: finish. Qed.

Lemma dh_loop_sh : forall d n fl s, dh_loop n fl (shift_out d s) = pmap (shift_out d) (dh_loop n fl s).
Proof.
  intros d n. induction n as [|n IH]; intros fl s; [reflexivity|].
  cbv [dh_loop]. fold dh_loop. rewrite dh_step_sh.
  destruct (dh_step fl s) as [s'|bs s'|s']; cbv [dsmap pmap fst snd]; [apply IH | reflexivity | reflexivity].
Qed.

Lemma deflate_huff_sh : forall d fl s, deflate_huff fl (shift_out d s) = pmap (shift_out d) (deflate_huff fl s).
Proof.
  intros d fl s. unfold deflate_huff. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite dh_loop_sh.
  destruct (dh_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail_sh].
Qed.
