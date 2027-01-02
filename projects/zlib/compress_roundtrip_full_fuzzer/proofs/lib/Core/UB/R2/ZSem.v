(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZSem — the inflate loop as trips, without fuel (pc-inflate,           ; Z1's S2)

    [inf_loop] runs [dispatch] under a fuel and answers [(SLeave, w)] when the fuel runs out, the same answer as a
    leave.  For the split argument a fuel-out is a pause at a trip boundary, so the loop is described by:
    - [Steps iv fl w v]: [v] is reached from [w] by trips that each answer [ARun];
    - [inf_loop_cases]: the loop's answer is a leave or a return after some trips, or a pause after some trips.
    [ivar_slow] is [ivar_ref] without the fast path; S1 relates the two. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Local Open Scope Z_scope.

Definition ivar_slow : ivariant := mkIV false true true lay_ref false.

Inductive Steps (iv : ivariant) (fl : Z) : iw -> iw -> Prop :=
| St_refl : forall w, Steps iv fl w w
| St_step : forall w u v, dispatch iv fl w = ARun tt u -> Steps iv fl u v -> Steps iv fl w v.

Lemma Steps_trans : forall iv fl w u v, Steps iv fl w u -> Steps iv fl u v -> Steps iv fl w v.
Proof.
  intros iv fl w u v H1. induction H1 as [w | w x y Hd Hs IH]; intros H2; [exact H2|].
  exact (St_step iv fl w x v Hd (IH H2)).
Qed.

Lemma Steps_one : forall iv fl w u, dispatch iv fl w = ARun tt u -> Steps iv fl w u.
Proof. intros iv fl w u H. exact (St_step iv fl w u u H (St_refl iv fl u)). Qed.

(** What one trip can answer. *)
Lemma ares_unit_cases : forall (r : ares unit), (exists u, r = ARun tt u) \/ (exists u, r = ALeave u)
  \/ (exists rc u, r = ARet rc u).
Proof.
  intros [[] u | u | rc u]; [left; exists u; reflexivity | right; left; exists u; reflexivity |].
  right; right. exists rc, u. reflexivity.
Qed.

(** The loop body, as inf_loop spells it. *)
Definition loop_body (iv : ivariant) (fl : Z) (w : iw) : iw + (istop * iw) :=
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Lemma iterK_cases : forall iv fl n w r,
  iterK_nat n (loop_body iv fl) w = r ->
  (exists v, r = inl v /\ Steps iv fl w v)
  \/ (exists u v, Steps iv fl w u /\ dispatch iv fl u = ALeave v /\ r = inr (SLeave, v))
  \/ (exists u rc v, Steps iv fl w u /\ dispatch iv fl u = ARet rc v /\ r = inr (SRet rc, v)).
Proof.
  intros iv fl n. induction n as [|n IH]; intros w r E.
  - cbn [iterK_nat] in E. subst r. left. exists w. split; [reflexivity | apply St_refl].
  - cbn [iterK_nat] in E. unfold loop_body at 1 in E.
    destruct (dispatch iv fl w) as [[] u | u | rc u] eqn:Ed.
    + destruct (IH u r E) as [(v & -> & Hs) | [(x & v & Hs & Hd & ->) | (x & rc & v & Hs & Hd & ->)]].
      * left. exists v. split; [reflexivity | exact (St_step iv fl w u v Ed Hs)].
      * right; left. exists x, v. split; [exact (St_step iv fl w u x Ed Hs) | split; [exact Hd | reflexivity]].
      * right; right. exists x, rc, v. split; [exact (St_step iv fl w u x Ed Hs) | split; [exact Hd | reflexivity]].
    + subst r. right; left. exists w, u. split; [apply St_refl | split; [exact Ed | reflexivity]].
    + subst r. right; right. exists w, rc, u. split; [apply St_refl | split; [exact Ed | reflexivity]].
Qed.

(** The loop's answer: a leave or a return after some trips, or a pause (the fuel ran out) after some trips. *)
Theorem inf_loop_cases : forall iv fl w stop v,
  inf_loop iv fl w = (stop, v) ->
  (stop = SLeave /\ exists u, Steps iv fl w u /\ dispatch iv fl u = ALeave v)
  \/ (exists rc, stop = SRet rc /\ exists u, Steps iv fl w u /\ dispatch iv fl u = ARet rc v)
  \/ (stop = SLeave /\ Steps iv fl w v).
Proof.
  intros iv fl w stop v E. unfold inf_loop in E. rewrite iterZ_nat in E.
  destruct (iterK_nat _ _ w) as [a|b] eqn:Ei.
  - injection E as <- <-. destruct (iterK_cases iv fl _ w _ Ei) as [(x & Ex & Hs) | [(u & x & _ & _ & Ex) | (u & rc & x & _ & _ & Ex)]];
      [|discriminate Ex|discriminate Ex].
    injection Ex as <-. right; right. split; [reflexivity | exact Hs].
  - subst b. destruct (iterK_cases iv fl _ w _ Ei) as [(x & Ex & _) | [(u & x & Hs & Hd & Ex) | (u & rc & x & Hs & Hd & Ex)]];
      [discriminate Ex| |].
    + injection Ex as -> ->. left. split; [reflexivity | exists u; split; [exact Hs | exact Hd]].
    + injection Ex as -> ->. right; left. exists rc. split; [reflexivity | exists u; split; [exact Hs | exact Hd]].
Qed.
