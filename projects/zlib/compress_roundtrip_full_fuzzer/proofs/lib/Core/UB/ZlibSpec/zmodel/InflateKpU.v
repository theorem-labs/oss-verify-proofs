(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.spec.zmodel.InflateKpU — the kp frame tool for the U arms (pc-inflate,           ;        R-3). NEW.

    spec/zmodel/InflateWbFrame's [rkp] / [kp] (an action keeps a state predicate) and its Section Kp lemmas, word
    for word, over the U add-on arms (UB.spec.zmodel.InflateArmsU: PULLBYTE, NEEDBITS_k, DECODE_k). The U twin of
                needs only these; taking them from here keeps the twin off InflateWbFrame's call-level part (and so off
    InflateCall and the Ieq chain behind it). *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
Local Open Scope Z_scope.

Definition rkp {A} (P : inflate_state -> Prop) (r : ares A) : Prop :=
  match r with ARun _ w => P (w_s w) | ALeave w => P (w_s w) | ARet _ w => P (w_s w) end.
(** an action that keeps the state predicate P *)
Definition kp {A} (P : inflate_state -> Prop) (m : AM A) : Prop := forall w, P (w_s w) -> rkp P (m w).

Section Kp.
  Variable P : inflate_state -> Prop.

  Lemma kp_ret : forall {A} (a : A), kp P (aret a). Proof. intros A a w H. exact H. Qed.
  Lemma kp_leave : forall {A}, kp P (@aleave A). Proof. intros A w H. exact H. Qed.
  Lemma kp_return : forall {A} rc, kp P (@areturn A rc). Proof. intros A rc w H. exact H. Qed.
  Lemma kp_bind : forall {A B} (m : AM A) (k : A -> AM B), kp P m -> (forall a, kp P (k a)) -> kp P (abind m k).
  Proof.
    intros A B m k Hm Hk w H. unfold abind. pose proof (Hm w H) as X.
    destruct (m w) as [a w'|w'|rc w']; cbn [rkp] in X |- *; [apply Hk; exact X| exact X| exact X].
  Qed.
  Lemma kp_ifd : forall {A} (b : bool) (m1 m2 : AM A), (b = true -> kp P m1) -> (b = false -> kp P m2) ->
    kp P (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; [apply H1| apply H2]; reflexivity. Qed.
  Lemma kp_gs : forall {A} (f : inflate_state -> A), kp P (gs f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_gs_id : forall {B} (k : inflate_state -> AM B), (forall s, kp P (k s)) -> kp P (abind (gs (fun s => s)) k).
  Proof. intros B k Hk w H. unfold abind, gs. apply Hk. exact H. Qed.
  Lemma kp_gr : forall {A} (f : iregs -> A), kp P (gr f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_ur : forall f, kp P (ur f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_uc : forall f, kp P (uc f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_us : forall f, (forall s, P s -> P (f s)) -> kp P (us f).
  Proof. intros f Hf [s c r] H. exact (Hf s H). Qed.
  Lemma kp_aget : forall {B} (k : iw -> AM B), (forall w, kp P (k w)) -> kp P (abind aget k).
  Proof. intros B k Hk w H. unfold abind, aget. apply Hk. exact H. Qed.
  Lemma kp_amodify : forall f, (forall w, P (w_s w) -> P (w_s (f w))) -> kp P (amodify f).
  Proof. intros f Hf w H. exact (Hf w H). Qed.
  Lemma kp_PULLBYTE : kp P PULLBYTE.
  Proof. intros [s c r] H. unfold PULLBYTE. cbn [w_r w_c]. destruct (ir_have r =? 0); exact H. Qed.
  Lemma kp_NEEDBITS_k : forall k n, kp P (NEEDBITS_k k n).
  Proof.
    induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kp_ret|].
    apply kp_bind; [apply kp_gr| intros b; apply kp_ifd; intros _; [apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]| apply kp_ret]].
  Qed.
  Lemma kp_DECODE_k : forall k p idx need, kp P (DECODE_k k p idx need).
  Proof.
    induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
    - apply kp_bind; [apply kp_gr| intros hd; apply kp_gs].
    - apply kp_bind; [apply kp_gr| intros hd]. apply kp_bind; [apply kp_gr| intros b].
      apply kp_bind; [apply kp_gs| intros here].
      apply kp_ifd; intros _; [apply kp_ret| apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]].
  Qed.
End Kp.
