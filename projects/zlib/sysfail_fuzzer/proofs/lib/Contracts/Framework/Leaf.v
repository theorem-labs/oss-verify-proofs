(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.

(* A register-only leaf returns in a0 and preserves all other registers. *)
Record registers := regs {
  mem : heap; fr : bvmap 5 word; fc : bv 32;
  x1 : word; x2 : word; x3 : word; x4 : word; x5 : word;
  x6 : word; x7 : word; x8 : word; x9 : word; x10 : word;
  x11 : word; x12 : word; x13 : word; x14 : word; x15 : word;
  x16 : word; x17 : word; x18 : word; x19 : word; x20 : word;
  x21 : word; x22 : word; x23 : word; x24 : word; x25 : word;
  x26 : word; x27 : word; x28 : word; x29 : word; x30 : word; x31 : word
}.

Definition at_args (rom : heap) (s : registers) (pc a0 a1 a2 a3 : word) :=
  MS (mkR (x1 s) (x2 s) (x3 s) (x4 s) (x5 s) (x6 s) (x7 s) (x8 s)
    (x9 s) a0 a1 a2 a3 (x14 s) (x15 s) (x16 s)
    (x17 s) (x18 s) (x19 s) (x20 s) (x21 s) (x22 s) (x23 s) (x24 s)
    (x25 s) (x26 s) (x27 s) (x28 s) (x29 s) (x30 s) (x31 s))
    (fr s) pc (fc s) None (mem s) rom.

Definition at_pc rom s pc a0 := at_args rom s pc a0 (x11 s) (x12 s) (x13 s).

Definition execution := (machine_state -> Prop) -> machine_state -> Prop.

Section Leaf.
Context {R T : Type} (rom : heap) (run : T -> execution) (entry : Z)
  (encode : R -> word) (represents : R -> word -> Prop).

Definition steps (s : registers) (a0 : word) :=
  forall t Q, run t Q (at_pc rom s (ret_pc (x1 s)) a0) ->
    run t Q (at_pc rom s (Z_to_bv 64 entry) (x10 s)).

Definition outcome (s : registers) (r : R) (n : heap) :=
  n = mem s /\ represents r (encode r) /\ steps s (encode r).

Definition abi : machine unit R :=
  Scalar.abi mem (fun _ _ => False) (fun _ => True) outcome (fun _ _ => True).

Theorem lift r : represents r (encode r) ->
  (forall s, steps s (encode r)) -> implements abi (fun _ => r).
Proof.
  intros Rep Run. apply Scalar.lift.
  - intros s v n _ [-> _] x _. reflexivity.
  - intros s _ _ _. exists (mem s). exact (conj eq_refl (conj Rep (Run s))).
Qed.

Theorem call r (H : implements abi (fun _ => r)) s F :
  holds F (mem s) ->
  exists n, outcome s r n /\ holds F n.
Proof.
  apply (Scalar.call _ _ H s tt F eq_refl (conj I I)).
  intros x X. contradiction.
Qed.
End Leaf.

(* Recover the register file from a native continuation. The direct ABI
   has unit trace state. The shadow ABI carries the caller's footprint. *)
Ltac with_registers project :=
  let target := lazymatch goal with
    | |- _ -> ?conclusion => conclusion
    | |- ?conclusion => conclusion
    end in
  lazymatch target with
  | ?exec ?t ?Q (MS (mkR ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14
      ?a15 ?a16 ?a17 ?a18 ?a19 ?a20 ?a21 ?a22 ?a23 ?a24 ?a25 ?a26 ?a27
      ?a28 ?a29 ?a30 ?a31) ?F _ ?fc None ?m _) =>
    let s := constr:(regs m F fc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
        a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31) in
    first [project s tt Q | project s t Q]
  end.
