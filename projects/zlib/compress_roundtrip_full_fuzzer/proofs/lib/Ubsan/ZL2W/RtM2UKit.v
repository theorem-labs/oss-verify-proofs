(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UKit — the UBSan twin of           's RtM2Kit (        ),                     the same text over
      the UBSan image (RtImageU.rtu_psegs); the kit is image-generic otherwise.

    Plain text follows.
    ZL2W.RtM2Kit — the frame kit for zlib-98kb's harness (plain 1.3.1 image): how the harness keeps gzio's
      abstract [env] / [frame] across its own frame writes and its callee calls.

    The harness's invariant is [env] at its OWN entry stack pointer [sp0] (the frame it carves below [sp0] is free
    stack there, so its writes keep [env] by [law_own_write]), with [frame] accumulated from its entry.  A callee is
    called at the frame base [fp]: [env] there by [law_push]; after the call, [env] at [fp] comes back to [sp0] by
    [law_pop], given that [fp, sp0) is still stack, which [law_frame_above] and the callee's own writes give. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

Lemma outside_dec : forall (X : list (Z * Z)) a, outside X a \/ ~ outside X a.
Proof.
  induction X as [|[l h] X IH]; intros a; cbn [outside]; [left; exact I|].
  destruct (IH a) as [H|H]; [|right; intros [_ H']; exact (H H')].
  destruct (Z_lt_dec a l) as [Hl|Hl]; [left; split; [lia| exact H]|].
  destruct (Z_lt_dec a h) as [Hh|Hh]; [right; intros [Hn _]; lia| left; split; [lia| exact H]].
Qed.

Section Kit.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
(** Client writes below the stack pointer, above the floor of some [env], are no client writes there (gzio's). *)
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].

(** [env] at the callee's stack pointer [fp], from [env] at [sp0] above it. *)
Lemma call_env : forall c s m O sp0 fp tp lo,
  env c s m O sp0 tp lo -> lo <= bv_unsigned fp <= bv_unsigned sp0 -> env c s m O fp tp lo.
Proof.
  intros c s m O sp0 fp tp lo E H.
  destruct LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  eapply L_push; [exact E| exact H| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

(** Back to [env] at [sp0] after a call at [fp], with [fp, sp0) still stack. *)
Lemma ret_env : forall c s m O sp0 fp tp lo s00 m00 O00,
  env c s m O fp tp lo -> env c s00 m00 O00 sp0 tp lo -> bv_unsigned fp <= bv_unsigned sp0 ->
  stk psegs m (bv_unsigned fp) (bv_unsigned sp0) -> env c s m O sp0 tp lo.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s m O sp0 fp tp lo s00 m00 O00 E E0 H S.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & L_pop & _).
  eapply L_pop; [exact E| exact E0| exact H| exact S].
Qed.

(** The harness's own writes, inside its free stack (and its owned blocks), keep [env] at [sp0] and add nothing
    to the frame it leaves its caller. *)
Lemma own_write : forall c s00 m00 s m m' O sp0 tp lo W,
  env c s m O sp0 tp lo -> frame c s00 s m00 m sp0 [] ->
  munch W m m' -> sub_fp W ((lo, bv_unsigned sp0) :: fp_of addr O) -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp0 tp lo /\ frame c s00 s m00 m' sp0 [].
Proof using St ptr Cl addr env frame client LAWS.
  intros c s00 m00 s m m' O sp0 tp lo W E F MU SUB WM MI.
  destruct LAWS as (_ & _ & _ & _ & L_own & _ & _ & _ & _ & L_ftr & _).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m') by (eapply munch_weaken; eassumption).
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI) as [E' F'].
  split; [exact E'| eapply L_ftr; [exact F| exact F']].
Qed.

(** A call at [fp] whose client writes lie in the free stack of [sp0] adds nothing to the frame left above
    [sp0]. *)
Lemma acc_call : forall c s00 m00 s s' m m' sp0 fp X O tp lo,
  frame c s00 s m00 m sp0 [] -> frame c s s' m m' fp X -> bv_unsigned fp <= bv_unsigned sp0 ->
  env c s m O sp0 tp lo -> Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp0) X ->
  frame c s00 s' m00 m' sp0 [].
Proof.
  intros c s00 m00 s s' m m' sp0 fp X O tp lo F0 F1 H E HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_ftr & L_fmono & _).
  pose proof (L_fmono c s s' m m' sp0 fp X X F1 H (fun x Hx => Hx)) as F2.
  pose proof (L_fdrop c s s' m m' sp0 X F2 ltac:(exists s, m, O, sp0, tp, lo; split; [exact E| exact HX])) as F3.
  eapply L_ftr; [exact F0| exact F3].
Qed.

(** What a call at [fp] leaves above [fp], outside its client writes, is unchanged. *)
Lemma agree_call : forall c s s' m m' fp X (x : word),
  frame c s s' m m' fp X -> bv_unsigned fp <= bv_unsigned x -> outside X (bv_unsigned x) -> m' x = m x.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X x F H HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  eapply L_above; [exact F| exact H| exact HX].
Qed.

(** [fp, sp0) stays stack across a call at [fp]: unchanged bytes keep their views, and the call's client writes
    are readable and writable after it. *)
Lemma stk_call : forall c s s' m m' (fp sp0 : word) X,
  stk psegs m (bv_unsigned fp) (bv_unsigned sp0) -> frame c s s' m m' fp X ->
  (forall a, bv_unsigned fp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  stk psegs m' (bv_unsigned fp) (bv_unsigned sp0).
Proof.
  intros c s s' m m' fp sp0 X (H0 & H1 & HS) F HX. split; [exact H0|]. split; [exact H1|].
  intros a Ha.
  destruct (outside_dec X a) as [Ho|Hn].
  - assert (E : m' (wa a) = m (wa a)).
    { eapply agree_call; [exact F| |]; rewrite wa_unsigned by lia; [lia| exact Ho]. }
    destruct (HS a Ha) as [Hw [b Hb]]. split.
    + unfold wview in *. rewrite E. exact Hw.
    + exists b. unfold mrd in *. rewrite E. exact Hb.
  - apply HX; [exact Ha| exact Hn].
Qed.

End Kit.
