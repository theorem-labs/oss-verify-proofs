(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Length.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Import Spec.

Section Bound.
Context {T : Type} (rom : heap) (run : T -> execution) (entry : Z).

Definition transfer (s : registers) (n r : Z) :=
  forall t Q, (forall a1 a2 a3, run t Q
    (at_args rom s (ret_pc (x1 s)) (Z_to_bv 64 r) a1 a2 a3)) ->
  run t Q (at_pc rom s (Z_to_bv 64 entry) (Z_to_bv 64 n)).

Definition abi := Length.abi mem valid (fun _ => True) transfer.

Theorem link :
  (forall s n, valid n -> transfer s n (Deflate.compressBound_m n)) -> bound abi.
Proof. intros Run. apply Length.link. intros s n V _. exact (Run s n V). Qed.

Theorem call (H : bound abi) s n F :
  valid n -> holds F (mem s) ->
  transfer s n (Deflate.compressBound_m n) /\ holds F (mem s).
Proof.
  intro V. exact (Length.call mem valid (fun _ => True) transfer _ H s n F V I).
Qed.

Theorem returned (H : bound abi) s n :
  valid n -> transfer s n (Deflate.compressBound_m n).
Proof. intro V. exact (proj1 (call H s n emp V I)). Qed.
End Bound.

Ltac project proof :=
  intros until x31;
  lazymatch goal with
  | |- (0 <= ?n < _)%Z -> _ =>
    let V := fresh in
    intro V; Leaf.with_registers ltac:(fun s t Q => exact (proof s n V t Q))
  end.
