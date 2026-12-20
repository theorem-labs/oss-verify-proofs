(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Hooked Reindex Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Resource Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.
Module State := GzipState.Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipParams Require Import Spec Site.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Record requirements := needs {
  represented : Prop;
  pinned : Prop;
  ready : Prop
}.

Section Caller.
Context {Layout Frame : Type}.
#[local] Abbreviation caller := (@entry Layout Frame).
Local Abbreviation w := (Z_to_bv 64).
Definition encode (t : caller) :=
  let s := r t in
  @here Layout Frame (arena t) (range t)
    (regs (mem s) (fr s) (fc s) (x1 s) (x2 s) (x3 s) (x4 s) (x5 s) (x6 s) (x7 s) (x8 s) (x9 s)
      (w (ptr t)) (w (level_arg t)) (w (strategy_arg t))
      (x13 s) (x14 s) (x15 s) (x16 s) (x17 s) (x18 s) (x19 s) (x20 s) (x21 s) (x22 s) (x23 s)
      (x24 s) (x25 s) (x26 s) (x27 s) (x28 s) (x29 s) (x30 s) (x31 s))
    (process t) (world t) (blocks t) (owned t) (frames t) (ptr t) (stream t)
    (level_arg t) (strategy_arg t) (low t) (budget t).

Variable target : Spec.layout.
Variable pack : caller -> Hooked.context (State.machine handle target).
Variable requires : caller -> requirements.

Definition conditions (t : caller) :=
  0 < ptr t < 2^64 /\ -2^31 <= level_arg t < 2^31 /\ -2^31 <= strategy_arg t < 2^31 /\
  represented (requires (encode t)) /\ pinned (requires (encode t)) /\ ready (requires (encode t)).

Definition abi := reindex (State.machine handle target) (fun t => pack (encode t)) conditions.

Lemma arguments t : conditions t ->
  bv_unsigned (x10 (r (encode t))) = ptr t /\
  bv_signed (x11 (r (encode t))) = level_arg t /\
  bv_signed (x12 (r (encode t))) = strategy_arg t.
Proof.
  intros (P & Lv & St & _). cbn [encode r x10 x11 x12].
  split; [apply MState.unsigned_lit; lia|].
  split; apply SFModel.signed_of_Z; lia.
Qed.

Definition site_statement (t : caller) : Prop :=
  0 < ptr t < 2^64 -> -2^31 <= level_arg t < 2^31 -> -2^31 <= strategy_arg t < 2^31 ->
  represented (requires (encode t)) -> pinned (requires (encode t)) -> ready (requires (encode t)) ->
  Hooked.perform abi model t (Hooked.returns abi t).

Definition provider :=
  forall L R ra sp gp tp t0 t1 t2 s0 s1 p level strategy a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK g lo B,
    site_statement (@here Layout Frame L R
      (regs m F fc ra sp gp tp t0 t1 t2 s0 s1 (w p) (w level) (w strategy) a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) st d LB LBL FK p g level strategy lo B).

Definition field_factor (t : caller) :=
  let loc := pack t in
  Factor.factor (represented (requires t))
    (holds (Resource.footprint (Ports.supply _ (Ports.resources (ports target)) loc))
      (Hooked.memory (State.machine handle target) loc)).

Variable split_fields : forall t, field_factor t.

Definition layout : Spec.layout :=
  State.bind handle abi (State.image handle target)
    (fun t => State.address handle target (pack (encode t)))
    (fun t => State.monitor handle target (pack (encode t))) (State.returned handle target)
    (fun t => Factor.earlier _ (Factor.earlier _ (Factor.earlier _
      (Factor.later _ (split_fields (encode t)))))) (fun t => State.finish handle target (pack (encode t))).

Lemma transport_site :
  (forall t, conditions t -> Hooked.valid (State.machine handle target) (pack (encode t))) ->
  Spec.contract target -> Spec.contract layout.
Proof.
  intros Ready C. apply Ports.lift. intros t H.
  exact (Ports.lower _ _ C _ (Ready t H)).
Qed.

Theorem lift_site : provider -> Spec.contract layout.
Proof.
  intros H. apply Ports.lift.
  intros [L R [m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6] st d LB LBL FK p g level strategy lo B]
    (P & Lv & St & Rep & Pin & Base).
  exact (H L R ra sp gp tp t0 t1 t2 s0 s1 p level strategy a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK g lo B P Lv St Rep Pin Base).
Qed.

Theorem lower_site : Spec.contract layout -> provider.
Proof.
  intros H. unfold provider. intros until B. unfold site_statement.
  intros P Lv St Rep Pin Base.
  apply (Ports.lower _ _ H). exact (conj P (conj Lv (conj St (conj Rep (conj Pin Base))))).
Qed.
End Caller.
