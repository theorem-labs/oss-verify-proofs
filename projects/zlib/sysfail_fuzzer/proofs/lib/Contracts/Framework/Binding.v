(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Fs.
(* A callback contract quantifies over all worlds. Its projection back to
   the register interface forgets the world and the service policy. *)
Definition witness := mkModel nil
  (mkVmMaps nil nil (Z_to_bv 64 0) (Z_to_bv 64 0) 0) IEof Fs.fs_empty None None None.

Record paired (effects behavior : Prop) : Prop := {
  callbacks : effects;
  logical : behavior
}.
Arguments callbacks {_ _} _.
Arguments logical {_ _} _.

Definition bind {E P : Prop} (refine : E -> P) (checked : E) : paired E P :=
  {| callbacks := checked; logical := refine checked |}.

Ltac discharge :=
  repeat first [assumption | exact I | reflexivity | split];
  vm_compute; discriminate.
