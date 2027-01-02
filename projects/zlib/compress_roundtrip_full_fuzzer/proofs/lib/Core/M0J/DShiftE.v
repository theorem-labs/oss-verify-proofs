(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftE — W3, the RD half, part E: the headers, the trailer, deflate_run, deflate_body and deflate
      commute with the total_out shift; RD_SHIFT and RD_SHIFT_CALL PROVED (              ,           , NEW).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftD.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.

Definition dfmap (f : DSt -> DSt) (r : DfOut) : DfOut :=
  match r with DfRet c s => DfRet c (f s) | DfUnmodelled => DfUnmodelled end.

(** split the ifs left inside constructor arguments, then compare *)
Ltac finish3 :=
  cbv beta iota delta [dsmap pmap dmapD dfmap]; recnorm;
  repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c end
                | match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end ]; recnorm);
  first [reflexivity | leaf_eq].

(** constructor-headed let values are substituted, never named: a named None / Some would later be destructed
    with its definition lost (DShiftE trace       ) *)
Ltac is_lit ::=
  fun v =>
  lazymatch v with
  | mkDSt _ _ _ _ _ _ _ => idtac
  | mkZStrm _ _ _ _ _ _ _ _ => idtac
  | pair _ _ => idtac
  | Some _ => idtac
  | None => idtac
  | DfRet _ _ => idtac
  | DfUnmodelled => idtac
  | _ => is_var v
  end.

(** a right-side head match on a closed call (a pair-destructuring let of a sub-call result) is destructed *)
Ltac step_rmatch :=
  lazymatch goal with
  | |- _ = ?W (match ?v with _ => _ end) =>
      tryif is_var v then fail else
      (lazymatch type of v with DSt => fail | ZStrm => fail | bool => fail | _ => destruct v; recnorm end)
  end.

(** step_hmatch without the ifs (those are step_if, which keeps the two sides on the same condition) *)
Ltac step_hmatch2 :=
  lazymatch goal with
  | |- (match ?v with _ => _ end) = _ =>
      tryif is_var v then fail else
      (lazymatch type of v with DSt => fail | ZStrm => fail | bool => fail | _ => destruct v; recnorm end)
  end.

(** a right-side let value that matches: split its scrutinee first (as rhs_val_if does for ifs) *)
Ltac rhs_val_match :=
  lazymatch goal with
  | |- _ = ?W (let x := (match ?v with _ => _ end) in _) =>
      lazymatch type of v with DSt => fail | ZStrm => fail | _ => first [clearbody v | idtac]; destruct v; recnorm end
  end.

(** destruct a matched variable only if it has no body *)
Ltac step_destr2 :=
  match goal with
  | |- context [match ?v with _ => _ end] =>
      is_var v;
      lazymatch type of v with DSt => fail | ZStrm => fail | _ => idtac end;
      destruct v; recnorm
  end.

Ltac walk3 rw d := repeat first [ rw d | float_r | float_l | rhs_val_if | rhs_val_match | rhs_let; lhs_let
                                | step_destr2 | step_if | step_hmatch2 | step_rmatch ].

(** ** 1. Headers and trailer *)

Lemma zlib_header_sh : forall d s, zlib_header (shift_out d s) = shift_out d (zlib_header s).
Proof.
  intros d s. change (shift_out d (zlib_header s)) with (dmapD (shift_out d) (zlib_header s)).
  cbv delta [zlib_header]. recnorm. walk2 rw_base d. all: finish3.
Qed.

Lemma gzip_header_sh : forall d s, gzip_header (shift_out d s) = shift_out d (gzip_header s).
Proof.
  intros d s. change (shift_out d (gzip_header s)) with (dmapD (shift_out d) (gzip_header s)).
  cbv delta [gzip_header]. recnorm. walk2 rw_base d. all: finish3.
Qed.

Lemma deflate_trailer_sh : forall d s, deflate_trailer (shift_out d s) = dfmap (shift_out d) (deflate_trailer s).
Proof. intros d s. cbv delta [deflate_trailer]. recnorm. walk2 rw_base d. all: finish3. Qed.

(** ** 2. deflate_run, deflate_body, deflate *)

Ltac rw_run d :=
  first
    [ rw_base d
    | match goal with |- context [dispatch ?f ?x] => rwH (dispatch_sh d f x) end
    | match goal with |- context [deflate_trailer ?x] => rwH (deflate_trailer_sh d x) end ].

Lemma deflate_run_sh : forall d fl s, deflate_run fl (shift_out d s) = dfmap (shift_out d) (deflate_run fl s).
Proof. intros d fl s. cbv delta [deflate_run]. recnorm. walk3 rw_run d. all: finish3. Qed.

Ltac rw_body d :=
  first
    [ rw_base d
    | match goal with |- context [zlib_header ?x] => rwH (zlib_header_sh d x) end
    | match goal with |- context [gzip_header ?x] => rwH (gzip_header_sh d x) end
    | match goal with |- context [deflate_run ?f ?x] => rwH (deflate_run_sh d f x) end ].

Lemma deflate_body_sh : forall d fl s, deflate_body fl (shift_out d s) = dfmap (shift_out d) (deflate_body fl s).
Proof. intros d fl s. cbv delta [deflate_body]. recnorm. walk3 rw_body d. all: finish3. Qed.

Ltac rw_top d :=
  first
    [ rw_base d
    | match goal with |- context [deflate_body ?f ?x] => rwH (deflate_body_sh d f x) end ].

Lemma deflate_sh : forall d fl s, deflate fl (shift_out d s) = dfmap (shift_out d) (deflate fl s).
Proof. intros d fl s. cbv delta [deflate]. recnorm. walk3 rw_top d. all: finish3. Qed.

(** ** 3. The statements *)

Theorem rd_shift : RD_SHIFT.
Proof. intros f d t. exact (deflate_sh d f t). Qed.

Theorem rd_shift_call_proved : RD_SHIFT_CALL.
Proof. exact (rd_shift_call rd_shift). Qed.
