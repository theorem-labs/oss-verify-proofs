(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Import Spec.

Fixpoint literal (rom : heap) (addr : Z) (bytes : list Z) : Prop :=
  match bytes with
  | nil => rom (Z_to_bv 64 addr) = Some (Z_to_bv 8 0)
  | b :: rest => rom (Z_to_bv 64 addr) = Some (Z_to_bv 8 b) /\
                 literal rom (addr + 1) rest
  end.

Definition represents (rom : heap) (r : answer) (a0 : word) :=
  match r with
  | Text bytes => literal rom (bv_unsigned a0) bytes
  | Number n => bv_unsigned a0 = n
  end.

Definition encode (version : Z) r :=
  Z_to_bv 64 (match r with Text _ => version | Number n => n end).

Section Link.
Context {T : Type} (rom : heap) (run : T -> execution)
  (version flags ptr : Z).

Definition entry op := match op with Version => version | Flags => flags end.
Definition api op := Leaf.abi rom run (entry op) (encode ptr) (represents rom).

Theorem link :
  represents rom (meaning Version) (Z_to_bv 64 ptr) ->
  (forall s, steps rom run version s (Z_to_bv 64 ptr)) ->
  (forall s, steps rom run flags s (encode ptr (meaning Flags))) ->
  info api.
Proof.
  intros Rep V F []; apply Leaf.lift.
  - exact Rep.
  - exact V.
  - reflexivity.
  - exact F.
Qed.

Theorem call (H : info api) op s F :
  holds F (mem s) ->
  represents rom (meaning op) (encode ptr (meaning op)) /\
  steps rom run (entry op) s (encode ptr (meaning op)) /\ holds F (mem s).
Proof.
  intro Frame.
  destruct (Leaf.call _ _ _ _ _ _ (H op) s F Frame) as (n & [-> [Rep Run]] & Post).
  exact (conj Rep (conj Run Post)).
Qed.

Theorem returned (H : info api) op s :
  steps rom run (entry op) s (encode ptr (meaning op)).
Proof. exact (proj1 (proj2 (call H op s emp I))). Qed.
End Link.

Ltac project proof :=
  intros until x31;
  Leaf.with_registers ltac:(fun s t Q => exact (proof s t Q)).
