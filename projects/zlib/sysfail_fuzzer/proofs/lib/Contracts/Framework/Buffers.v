(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource Target Factor.
Open Scope Z_scope.
Import ListNotations.

(* Both length pointers and the writable prefix share the same access
   interpretation. A missing source-length pointer contributes no cell. *)
Definition destination segs (access : Z -> Z -> assertion)
    dst cap len (used : option Z) junk n :=
  Resource.Build_resource
    (Target.destination segs dst cap len (match used with Some a => a | None => 0 end) junk n)
    (Resource.both (access dst (Z.max 1 cap))
      (Resource.both (access len 8) (match used with Some a => access a 8 | None => emp end))).

Definition plain (_ _ : Z) := emp.

Ltac extract segs m src xs dst cap len ptr junk monitor :=
  let A := constr:(
    (bytes_at segs m src (map (Z_to_bv 8) xs) /\ Forall (fun b => 0 <= b < 256) xs) /\
    (rw_cells segs m dst [CB (Z.to_nat cap) junk] /\
      rw_cells segs m len [C8 (Z_to_bv 64 cap)] /\
      (ptr <> 0 -> rw_cells segs m ptr [C8 (Z_to_bv 64 (Z.of_nat (length xs)))])) /\ monitor) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let f := constr:(ltac:(Factor.gather) : Factor.factor P A) in exact f
  end.
