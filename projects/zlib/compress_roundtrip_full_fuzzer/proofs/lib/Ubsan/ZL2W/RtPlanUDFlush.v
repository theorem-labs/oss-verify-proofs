(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlanDFlush — no deflate step of a decoded plan has flush Z_FINISH (          ,           ).  NEW.

    rt_deflate_flush takes one byte mod 5 over none, partial, sync, full and block, never finish (the caller
    finishes: harness l.67); RtLoop's [dflush_of] is that table.  So a deflate step's own flush is never 4, and in
    memory mode only the stream's last step finishes.  Pure arithmetic on RtLoop's decoder; no premise on the
    input. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.UU_rt_plan_chainA
  Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UMemDefs.
Import ListNotations.
Local Open Scope Z_scope.

(** a plan's deflate steps never ask Z_FINISH themselves *)
Definition dflush_ok (pl : rt_plan) : Prop :=
  forall k, (k < 8)%nat -> st_flush (nth k (p_d pl) dflt_step) <> 4.

Lemma dflush_ne4 : forall b, dflush_of b <> 4.
Proof.
  intros b. unfold dflush_of.
  destruct (Z.to_nat (b mod 5)) as [|[|[|[|[|k]]]]]; cbn; unfold RZ_NO_FLUSH, RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH,
    RZ_FULL_FLUSH, RZ_BLOCK; try lia.
  destruct k; cbn; lia.
Qed.

Lemma steps_fl_ne4 : forall n fl c, (forall b, fl b <> 4) -> Forall (fun st => st_flush st <> 4) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl c HF; cbn [steps_of]; [constructor|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1].
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2].
  destruct (rd8 c2) as [f c3].
  destruct (steps_of n fl c3) as [rest c4] eqn:E4.
  cbn [fst]. constructor.
  - cbn [st_flush]. apply HF.
  - pose proof (IH fl c3 HF) as H. rewrite E4 in H. exact H.
Qed.

Lemma Forall_nth_d4 : forall {A} (P : A -> Prop) (l : list A) k d, Forall P l -> P d -> P (nth k l d).
Proof.
  intros A P l. induction l as [|x l IH]; intros k d H Hd; destruct k; cbn; try exact Hd.
  - inversion H; assumption.
  - inversion H; subst. apply IH; assumption.
Qed.

(** r2 (unit-d        (3)): every inflate slot's flush is 0 .. 6 (RtM2MemDefs.iflush_ok) *)
Lemma iflush_06 : forall b, 0 <= iflush_of b <= 6.
Proof.
  intros b. unfold iflush_of.
  destruct (Z.to_nat (b mod 5)) as [|[|[|[|[|k]]]]]; cbn; unfold RZ_NO_FLUSH, RZ_SYNC_FLUSH, RZ_BLOCK, RZ_TREES,
    RZ_FINISH; try lia.
  destruct k; cbn; lia.
Qed.

Lemma steps_fl_06 : forall n fl c, (forall b, 0 <= fl b <= 6) ->
  Forall (fun st => 0 <= st_flush st <= 6) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl c HF; cbn [steps_of]; [constructor|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1].
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2].
  destruct (rd8 c2) as [f c3].
  destruct (steps_of n fl c3) as [rest c4] eqn:E4.
  cbn [fst]. constructor.
  - cbn [st_flush]. apply HF.
  - pose proof (IH fl c3 HF) as H. rewrite E4 in H. exact H.
Qed.

Theorem plan_decode_iflush : forall c, iflush_ok (fst (plan_decode c)).
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1]; cbv beta iota.
  destruct (rd8 c1) as [m c2]; cbv beta iota. destruct (rd8 c2) as [bd c3]; cbv beta iota.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]; cbv beta iota.
  destruct (rd8 c4) as [bi c5]; cbv beta iota.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6] eqn:E6; cbv beta iota.
  unfold iflush_ok. cbn [fst p_i]. intros k _.
  pose proof (steps_fl_06 RT_STEPS iflush_of c5 iflush_06) as HI. rewrite E6 in HI. cbn [fst] in HI.
  apply (Forall_nth_d4 (fun st => 0 <= st_flush st <= 6) is k dflt_step HI).
  unfold dflt_step, RZ_NO_FLUSH. cbn [st_flush]. lia.
Qed.

Theorem plan_decode_dflush : forall c, dflush_ok (fst (plan_decode c)).
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1]; cbv beta iota.
  destruct (rd8 c1) as [m c2]; cbv beta iota. destruct (rd8 c2) as [bd c3]; cbv beta iota.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4] eqn:E4; cbv beta iota.
  destruct (rd8 c4) as [bi c5]; cbv beta iota.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]; cbv beta iota.
  unfold dflush_ok. cbn [fst p_d]. intros k _.
  pose proof (steps_fl_ne4 RT_STEPS dflush_of c3 dflush_ne4) as HD. rewrite E4 in HD. cbn [fst] in HD.
  apply (Forall_nth_d4 (fun st => st_flush st <> 4) ds k dflt_step HD).
  unfold dflt_step, RZ_NO_FLUSH. cbn [st_flush]. lia.
Qed.
