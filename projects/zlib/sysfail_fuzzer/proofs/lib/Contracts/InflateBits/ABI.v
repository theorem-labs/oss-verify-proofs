(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Backend.
Open Scope Z_scope.

Record invocation (S : Type) := issue { base : S; count : Z; data : Z }.
Arguments issue {_} _ _ _.
Arguments base {_} _.
Arguments count {_} _.
Arguments data {_} _.

Section Mark.
Context {S : Type} (b : backend S) (pc : Z) (pre : S -> Prop)
    (scratch : S -> region) (post : S -> Z -> machine_state -> Prop).
Definition mark_start s := at_pc (rom b) (registers_at b s)
  (Z_to_bv 64 pc) (Z_to_bv 64 (stream_at b s)).
Definition mark_image
    (frame : forall s v ms, post s v ms -> modifies (scratch s) (memory b s) (ms_mem ms)) :
    mark_layout :=
  bind b (fun s => s) (state_at b) mark_start scratch pre post frame.
End Mark.

Section Prime.
Context {S : Type} (b : backend S) (pc : Z) (pre : S -> Prop)
    (scratch : S -> region) (post : S -> result -> machine_state -> Prop).
Definition argument (i : invocation S) := args (state_at b (base i)) (count i) (data i).
Definition ready (i : invocation S) :=
  pre (base i) /\ -2^31 <= count i < 2^31 /\ -2^31 <= data i < 2^31.
Definition prime_image
    (frame : forall s v ms, post s v ms -> modifies (scratch s) (memory b s) (ms_mem ms)) :
    prime_layout :=
  bind b base argument (fun i => start2 b pc (base i) (count i) (data i))
    (fun i => scratch (base i)) ready (fun i => post (base i)) (fun i => frame (base i)).
End Prime.
