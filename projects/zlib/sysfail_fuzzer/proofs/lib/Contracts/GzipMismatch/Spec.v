(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

(* The close variant mismatches a live stream. Both leave it open and
   return Z_STREAM_ERROR. The footprint is local to the machine call. *)
Definition model (_ : bool) := (-2)%Z.
Definition layout := Operation.layout bool Z.
Definition contract (L : layout) := Operation.contract L model.
Definition call (L : layout) := Operation.call L model.
Definition agree {I : Type} := @Operation.agree _ _ model I.
