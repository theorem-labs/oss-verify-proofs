(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

Record input := args { header : gz_header; initial : deflate_state; count : Z }.
Definition model i := DeflateApi2.deflateBound_gm (header i) (initial i) (count i).
Definition layout := Operation.layout input Z.
Definition contract (L : layout) := Operation.contract L model.
Definition call (L : layout) := Operation.call L model.
Definition agree {I : Type} := @Operation.agree _ _ model I.

(* Only the entry address changes on this tail call. Abstract the existing
   statement over its named symbol, leaving its side conditions intact. *)
Ltac relocate stmt symbol pc :=
  let ty := eval hnf in stmt in
  let fn := eval pattern symbol in ty in
  lazymatch fn with ?body symbol => exact (body pc) end.
