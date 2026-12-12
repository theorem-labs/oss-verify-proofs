(** * M0J.DShiftD — W3, the RD half, part D: deflate_stored and dispatch commute with the total_out shift
      (              ,           , NEW).  The walk of M0J.DShiftB, with two more steps: a head match on a closed
      call is destructed, and Some / identity wrappers are walked through.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftStmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DShiftC.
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

(* a write total_out + n on a shifted stream gives (T + d) + n; move d last so the stream is a shZ again *)
Ltac rw_arith d := match goal with |- context [?a + d + ?b] => rewrite (Z.add_shuffle0 a d b) end.
Ltac rw_sa d := first [ rw_arith d | rw_base d ].

(** ** 1. The stored loop *)

Lemma dst_step_sh : forall d fl mb s, dst_step fl mb (shift_out d s) = pmap (shift_out d) (dst_step fl mb s).
Proof. intros d fl mb s. cbv delta [dst_step zmin]. recnorm. walk2 rw_sa d. all: finish2. Qed.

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
Proof. intros d fl g s. cbv delta [dst_tail zmin]. recnorm. walk2 rw_sa d. all: finish2. Qed.

Ltac rw_st d :=
  first
    [ rw_base d
    | match goal with |- context [dst_loop ?n ?f ?m ?x] => rwH (dst_loop_sh d n f m x) end
    | match goal with |- context [dst_win_update ?g ?u ?x] => rwH (dst_win_update_sh d g u x) end
    | match goal with |- context [dst_highwater ?x] => rwH (dst_highwater_sh d x) end
    | match goal with |- context [dst_tail ?f ?g ?x] => rwH (dst_tail_sh d f g x) end ].

Lemma deflate_stored_sh : forall d fl s,
  deflate_stored fl (shift_out d s) = pmap (shift_out d) (deflate_stored fl s).
Proof. intros d fl s. cbv delta [deflate_stored zmin]. recnorm. walk2 rw_st d. all: finish2. Qed.

(** ** 2. dispatch *)

Ltac rw_dsp d :=
  first
    [ match goal with |- context [deflate_stored ?f ?x] => rwH (deflate_stored_sh d f x) end
    | match goal with |- context [deflate_huff ?f ?x] => rwH (deflate_huff_sh d f x) end
    | match goal with |- context [deflate_rle ?f ?x] => rwH (deflate_rle_sh d f x) end
    | match goal with |- context [deflate_fast ?f ?x] => rwH (deflate_fast_sh d f x) end
    | match goal with |- context [deflate_slow ?f ?x] => rwH (deflate_slow_sh d f x) end ].

Lemma dispatch_sh : forall d fl s, dispatch fl (shift_out d s) = pmap (shift_out d) (dispatch fl s).
Proof. intros d fl s. cbv delta [dispatch]. recnorm. walk2 rw_dsp d. all: finish2. Qed.
