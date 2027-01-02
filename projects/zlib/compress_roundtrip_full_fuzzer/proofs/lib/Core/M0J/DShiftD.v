(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftD — W3, the RD half, part D: deflate_stored and dispatch commute with the total_out shift
      (              ,           , NEW).  The walk of M0J.DShiftB, with two more steps: a head match on a closed
      call is destructed, and Some / identity wrappers are walked through.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftC.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.

(** an identity wrapper recnorm does not unfold, for DSt-valued bodies *)
Definition dmapD (f : DSt -> DSt) (s : DSt) : DSt := f s.

Ltac is_lit ::=
  fun v =>
  lazymatch v with
  | mkDSt _ _ _ _ _ _ _ => idtac
  | mkZStrm _ _ _ _ _ _ _ _ => idtac
  | pair _ _ => idtac
  | Some _ => idtac
  | _ => is_var v
  end.

Ltac step_hmatch :=
  lazymatch goal with
  | |- (match ?v with _ => _ end) = _ =>
      tryif is_var v then fail else
      (lazymatch type of v with DSt => fail | ZStrm => fail | _ => destruct v; recnorm end)
  end.

Ltac walk2 rw d := repeat first [ rw d | float_r | float_l | rhs_val_if | rhs_let; lhs_let | step_destr
                                | step_hmatch | step_if ].

Ltac finish2 := cbv beta iota delta [dsmap pmap dmapD]; recnorm; first [reflexivity | leaf_eq].

(** ** 1. The stored loop *)

Lemma dst_step_sh : forall d fl mb s, dst_step fl mb (shift_out d s) = pmap (shift_out d) (dst_step fl mb s).
Proof. intros d fl mb s. cbv beta delta [dst_step]. sh_walk d. Qed.

Lemma dst_loop_sh : forall d n fl mb s,
  dst_loop n fl mb (shift_out d s) = pmap (shift_out d) (dst_loop n fl mb s).
Proof.
  intros d n. induction n as [|n IH]; intros fl mb s; [reflexivity|].
  cbv [dst_loop]. fold dst_loop. rewrite dst_step_sh.
  destruct (dst_step fl mb s) as [[b last] s']; cbv [pmap fst snd].
  destruct b; [reflexivity|]. destruct (last =? 0); [apply IH | reflexivity].
Qed.

Lemma dst_win_update_sh : forall d g used s,
  dst_win_update g used (shift_out d s) = shift_out d (dst_win_update g used s).
Proof.
  intros d g used s. change (shift_out d (dst_win_update g used s)) with (dmapD (shift_out d) (dst_win_update g used s)).
  cbv delta [dst_win_update zmin]. recnorm. walk2 rw_base d. all: finish2.
Qed.

Lemma dst_highwater_sh : forall d s, dst_highwater (shift_out d s) = shift_out d (dst_highwater s).
Proof.
  intros d s. change (shift_out d (dst_highwater s)) with (dmapD (shift_out d) (dst_highwater s)).
  cbv delta [dst_highwater]. recnorm. walk2 rw_base d. all: finish2.
Qed.

Lemma dst_tail_sh : forall d fl g s, dst_tail fl g (shift_out d s) = pmap (shift_out d) (dst_tail fl g s).
Proof. intros d fl g s. cbv beta delta [dst_tail]. sh_walk d. Qed.

#[local] Hint Rewrite dst_loop_sh dst_win_update_sh dst_highwater_sh dst_tail_sh : shdb.

Lemma deflate_stored_sh : forall d fl s,
  deflate_stored fl (shift_out d s) = pmap (shift_out d) (deflate_stored fl s).
Proof. intros d fl s. cbv beta delta [deflate_stored]. sh_walk d. Qed.

(** ** 2. dispatch *)

#[local] Hint Rewrite deflate_stored_sh deflate_huff_sh deflate_rle_sh deflate_fast_sh deflate_slow_sh : shdb.

Lemma dispatch_sh : forall d fl s, dispatch fl (shift_out d s) = pmap (shift_out d) (dispatch fl s).
Proof. intros d fl s. cbv beta delta [dispatch]. sh_walk d. Qed.
