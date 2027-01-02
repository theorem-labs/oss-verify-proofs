(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2KitB.v from ZL2W/RtM2KitA.v, stage md5                                  *)
(** * ZL2W.RtM2KitB — DRAFT r0 (g-residue,           ;       's ASan composition): RtM2Kit's frame kit on the
      round-trip ASan image (RtImageB): the same lemmas and proofs with [psegs := RtImageB.rtb_psegs].
      [outside_dec] is RtM2Kit's (image-free). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2Kit.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section KitA.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].

Lemma call_env : forall c s m O sp0 fp tp lo,
  env c s m O sp0 tp lo -> lo <= bv_unsigned fp <= bv_unsigned sp0 -> env c s m O fp tp lo.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s m O sp0 fp tp lo E H.
  destruct LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  eapply L_push; [exact E| exact H| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

Lemma ret_env : forall c s m O sp0 fp tp lo s00 m00 O00,
  env c s m O fp tp lo -> env c s00 m00 O00 sp0 tp lo -> bv_unsigned fp <= bv_unsigned sp0 ->
  stk psegs m (bv_unsigned fp) (bv_unsigned sp0) -> env c s m O sp0 tp lo.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s m O sp0 fp tp lo s00 m00 O00 E E0 H S.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & L_pop & _).
  eapply L_pop; [exact E| exact E0| exact H| exact S].
Qed.

Lemma own_write : forall c s00 m00 s m m' O sp0 tp lo W,
  env c s m O sp0 tp lo -> frame c s00 s m00 m sp0 [] ->
  munch W m m' -> sub_fp W ((lo, bv_unsigned sp0) :: fp_of addr O) -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp0 tp lo /\ frame c s00 s m00 m' sp0 [].
Proof.
  intros c s00 m00 s m m' O sp0 tp lo W E F MU SUB WM MI.
  destruct LAWS as (_ & _ & _ & _ & L_own & _ & _ & _ & _ & L_ftr & _).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m') by (eapply munch_weaken; eassumption).
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI) as [E' F'].
  split; [exact E'| eapply L_ftr; [exact F| exact F']].
Qed.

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

Lemma agree_call : forall c s s' m m' fp X (x : word),
  frame c s s' m m' fp X -> bv_unsigned fp <= bv_unsigned x -> outside X (bv_unsigned x) -> m' x = m x.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X x F H HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  eapply L_above; [exact F| exact H| exact HX].
Qed.

Lemma stk_call : forall c s s' m m' (fp sp0 : word) X,
  stk psegs m (bv_unsigned fp) (bv_unsigned sp0) -> frame c s s' m m' fp X ->
  (forall a, bv_unsigned fp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  stk psegs m' (bv_unsigned fp) (bv_unsigned sp0).
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp sp0 X (H0 & H1 & HS) F HX. split; [exact H0|]. split; [exact H1|].
  intros a Ha.
  destruct (RtM2Kit.outside_dec X a) as [Ho|Hn].
  - assert (E : m' (wa a) = m (wa a)).
    { eapply agree_call; [exact F| |]; rewrite wa_unsigned by lia; [lia| exact Ho]. }
    destruct (HS a Ha) as [Hw [b Hb]]. split.
    + unfold wview in *. rewrite E. exact Hw.
    + exists b. unfold mrd in *. rewrite E. exact Hb.
  - apply HX; [exact Ha| exact Hn].
Qed.

End KitA.
