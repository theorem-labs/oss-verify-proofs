(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftB — W3, the RD half, part B: the four compression functions commute with the total_out shift
      (              ,           , NEW).

    METHOD (DShiftT prototypes,              ).  [unfold] and whole-goal zeta expand the let towers; every
    traversal (rewrite, set, destruct) is then slow and autorewrite never ends.  So the body is unfolded by delta
    only ([cbv delta [f]]), its records are computed by [recnorm] (cbv without zeta), and the two sides are walked in
    lock step ([walk]):
    - a right-side let value that is not a record / pair literal is NAMED by [set]; the same subterm inside the left
      value is named with it;
    - each head let is then substituted;
    - a right-side let value that branches is split first;
    - a sub-call on a shifted state is rewritten by its own lemma (the lemma instance at the right-side argument,
      normalized the same way);
    - a match on a named pair / constructor variable is destructed;
    - head ifs are split on their shared condition.
    The leaves are then equal records.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LetStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.

(** ** 1. Result maps and the walk *)

Definition dsmap (f : DSt -> DSt) (r : DsStep) : DsStep :=
  match r with DsCont s => DsCont (f s) | DsRet bs s => DsRet bs (f s) | DsBreak s => DsBreak (f s) end.
Definition pmap {A : Type} (f : DSt -> DSt) (r : A * DSt) : A * DSt := (fst r, f (snd r)).

Lemma pmap_fb : forall d l s,
  (fst (flush_block l s), shift_out d (snd (flush_block l s))) = pmap (shift_out d) (flush_block l s).
Proof. reflexivity. Qed.

Ltac recnorm := cbv beta iota delta [shift_out shZ setD_cfg setD_status setD_lastflush setD_wrap setD_ts
    setD_ls setD_strm setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout setZ_adler setZ_datatype
    d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm zs_in zs_done zs_out zs_availout zs_totalin zs_totalout
    zs_adler zs_datatype fst snd].
Ltac recnorm_in H := cbv beta iota delta [shift_out shZ setD_cfg setD_status setD_lastflush setD_wrap setD_ts
    setD_ls setD_strm setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout setZ_adler setZ_datatype
    d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm zs_in zs_done zs_out zs_availout zs_totalin zs_totalout
    zs_adler zs_datatype fst snd pmap dsmap] in H.

Ltac is_lit v :=
  lazymatch v with
  | mkDSt _ _ _ _ _ _ _ => idtac
  | mkZStrm _ _ _ _ _ _ _ _ => idtac
  | pair _ _ => idtac
  | _ => is_var v
  end.

Ltac rhs_let :=
  lazymatch goal with
  | |- _ = ?W (let x := ?v in _) =>
      tryif is_lit v then idtac else (let X := fresh "X" in set (X := v))
  end;
  lazymatch goal with
  | |- ?L = ?W (let x := ?v in @?B x) => change (L = W (B v)); recnorm
  end.

Ltac lhs_let :=
  lazymatch goal with
  | |- (let x := ?v in @?B x) = ?R => change (B v = R); recnorm
  end.

Ltac rhs_val_if :=
  lazymatch goal with
  | |- _ = ?W (let x := (if ?c then _ else _) in _) => destruct c; recnorm
  end.

Ltac step_if :=
  lazymatch goal with
  | |- (if ?c then _ else _) = ?W (if ?c' then _ else _) =>
      tryif constr_eq c c' then (destruct c; recnorm)
      else (match c with context [if ?c2 then _ else _] => destruct c2; recnorm end)
  | |- (if ?c then _ else _) = _ => destruct c; recnorm
  end.

Ltac step_destr :=
  match goal with
  | |- context [match ?v with _ => _ end] =>
      is_var v;
      lazymatch type of v with DSt => fail | ZStrm => fail | _ => idtac end;
      first [clearbody v | idtac]; destruct v; recnorm
  end.

(* a let value that is itself a let: float the inner let out, on either side *)
Ltac float_r :=
  lazymatch goal with
  | |- ?L = ?W (let x := (let y := ?v2 in @?b2 y) in @?B x) =>
      change (L = W (let y := v2 in let x := b2 y in B x)); cbv beta
  end.
Ltac float_l :=
  lazymatch goal with
  | |- (let x := (let y := ?v2 in @?b2 y) in @?B x) = ?R =>
      change ((let y := v2 in let x := b2 y in B x) = R); cbv beta
  end.

Ltac rwH H := let E := fresh "E" in pose proof H as E; recnorm_in E; rewrite E; clear E; recnorm.

Ltac rw_base d :=
  first
    [ match goal with |- context [flush_block ?l ?x] =>
        rwH (flush_block_sh d l x);
        let o := fresh "o" in let s4 := fresh "s4" in destruct (flush_block l x) as [o s4]; recnorm end
    | match goal with |- context [flush_block_only ?l ?x] => rwH (flush_block_only_sh d l x) end
    | match goal with |- context [flush_pending ?x] => rwH (flush_pending_sh d x) end
    | match goal with |- context [fill_if ?b ?x] => rwH (fill_if_sh d b x) end
    | match goal with |- context [read_buf ?w ?n ?x] => rwH (read_buf_sh d w n x) end ].

Ltac walk rw d := repeat first [ rw d | float_r | float_l | rhs_val_if | rhs_let; lhs_let | step_destr | step_if ].

Ltac leaf_eq :=
  repeat match goal with
         | |- mkDSt _ _ _ _ _ _ _ = mkDSt _ _ _ _ _ _ _ => f_equal
         | |- mkZStrm _ _ _ _ _ _ _ _ = mkZStrm _ _ _ _ _ _ _ _ => f_equal
         | |- pair _ _ = pair _ _ => f_equal
         | |- DsCont _ = DsCont _ => f_equal
         | |- DsRet _ _ = DsRet _ _ => f_equal
         | |- DsBreak _ = DsBreak _ => f_equal
         | |- DfRet _ _ = DfRet _ _ => f_equal
         end; try lia.

Ltac finish := cbv beta iota delta [dsmap pmap]; recnorm; first [reflexivity | leaf_eq].

(** The long bodies go one let at a time ([LetStep.lock_step]): the records stay folded, a let value on the shifted
    state is the shift of the value on the state, and the rest of the body sees a variable. *)
#[global] Hint Rewrite flush_block_sh flush_block_only_sh flush_pending_sh fill_if_sh read_buf_sh : shdb.
Ltac sh_side := autorewrite with shdb; reflexivity.
Ltac sh_walk d := lock_step (shift_out d) (shZ d) sh_side.

(** ** 2. deflate_slow *)

Lemma ds_body_sh : forall d fl s, ds_body fl (shift_out d s) = dsmap (shift_out d) (ds_body fl s).
Proof. intros d fl s. cbv beta delta [ds_body]. sh_walk d. Qed.

Ltac rw_ds d :=
  first [ rw_base d | match goal with |- context [ds_body ?f ?x] => rwH (ds_body_sh d f x) end ].

Lemma ds_step_sh : forall d fl s, ds_step fl (shift_out d s) = dsmap (shift_out d) (ds_step fl s).
Proof. intros d fl s. cbv delta [ds_step ds_fill ds_need]. recnorm. walk rw_ds d. all: finish. Qed.

Lemma ds_loop_sh : forall d n fl s, ds_loop n fl (shift_out d s) = pmap (shift_out d) (ds_loop n fl s).
Proof.
  intros d n. induction n as [|n IH]; intros fl s; [reflexivity|].
  cbv [ds_loop]. fold ds_loop. rewrite ds_step_sh.
  destruct (ds_step fl s) as [s'|bs s'|s']; cbv [dsmap pmap fst snd]; [apply IH | reflexivity | reflexivity].
Qed.

Lemma ds_tail_sh : forall d fl e i s, ds_tail fl e i (shift_out d s) = pmap (shift_out d) (ds_tail fl e i s).
Proof. intros d fl e i s. cbv beta delta [ds_tail]. sh_walk d. Qed.

Lemma deflate_slow_sh : forall d fl s, deflate_slow fl (shift_out d s) = pmap (shift_out d) (deflate_slow fl s).
Proof.
  intros d fl s. unfold deflate_slow. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite ds_loop_sh.
  destruct (ds_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail_sh].
Qed.
