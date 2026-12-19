(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Target Channel Resource Factor.
Open Scope Z_scope.
Import ListNotations.

Definition at32 (segs : list Segment) (p : Z) (w : word) : assertion.
Proof.
  refine {| support := Channel.span p 4; holds := fun m => rw_cells segs m p [C4 w] |}.
  intros m n E H. exact (Target.transfer segs _ _ _ _ _ E H (fun _ h => h)).
Defined.

(* The two cells or ranges are separate even when the shadow checks
   for them refer to a common granule. *)
Definition pair (a b u v : assertion) :=
  Resource.sep (Resource.Build_resource a u) (Resource.Build_resource b v).

Ltac extract left right watches :=
  let A := constr:(left /\ right /\ watches) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let f := constr:(ltac:(Factor.gather) : Factor.factor P A) in
    refine (Channel.separate (X := _) f _)
  end.

Ltac apart :=
  let V := fresh in let x := fresh in let I := fresh in let O := fresh in
  intros V x I O; cbn [support Resource.payload Channel.space at32] in I, O; unfold Channel.span in I, O;
  repeat match type of V with _ /\ _ => destruct V as [? V] end;
  match goal with
  | H : _ <= _ \/ _ <= _ |- _ => clear - I O H; lia
  end.
