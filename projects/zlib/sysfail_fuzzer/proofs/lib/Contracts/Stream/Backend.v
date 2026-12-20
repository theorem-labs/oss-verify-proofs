(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
Open Scope Z_scope.

Record backend_for (T S : Type) := {
  rom : heap;
  registers_at : S -> registers;
  stream_at : S -> Z;
  state_at : S -> T;
  run : S -> execution;
  mono : forall s pc (P Q : machine_state -> Prop), run s P pc -> (forall r, P r -> Q r) -> run s Q pc
}.
Definition backend := backend_for inflate_state.
Arguments rom {_ _} _.
Arguments registers_at {_ _} _ _.
Arguments stream_at {_ _} _ _.
Arguments state_at {_ _} _ _.
Arguments run {_ _} _ _ _ _.
Arguments mono {_ _} _ _ _ _ _ _ _.

Section Calls.
Context {T S : Type} (b : backend_for T S).
Definition memory s := mem (registers_at b s).

Definition start1 pc s a1 :=
  let r := registers_at b s in
  at_args (rom b) r (Z_to_bv 64 pc) (Z_to_bv 64 (stream_at b s))
    (Z_to_bv 64 a1) (x12 r) (x13 r).

Definition start2 pc s a1 a2 :=
  let r := registers_at b s in
  at_args (rom b) r (Z_to_bv 64 pc) (Z_to_bv 64 (stream_at b s))
    (Z_to_bv 64 a1) (Z_to_bv 64 a2) (x13 r).

Definition bind {I A B : Type} (base : I -> S) (argument : I -> A)
    (start : I -> machine_state) (scratch : I -> region) (pre : I -> Prop)
    (post : I -> B -> machine_state -> Prop)
    (frame : forall i v ms, post i v ms -> modifies (scratch i) (memory (base i)) (ms_mem ms)) :
    Operation.layout A B :=
  {| Operation.context := I; Operation.argument := argument;
     Operation.memory := fun i => memory (base i); Operation.scratch := scratch;
     Operation.valid := pre; Operation.run := fun i Q => run b (base i) Q (start i);
     Operation.returns := post; Operation.mono := fun i => mono b (base i) (start i);
     Operation.preserve := frame |}.
End Calls.
