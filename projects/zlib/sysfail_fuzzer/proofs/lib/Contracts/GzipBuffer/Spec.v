(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.
Open Scope Z_scope.

Record request := inputs { present : bool; mode : Z; size : Z; wanted : Z }.
Inductive result := Refused (status : Z) | Accepted (new_size : Z).
Definition model (i : request) :=
  let r := if present i then gzbuffer_rc (mode i) (size i) (wanted i) else -1 in
  if r =? 0 then Accepted (gzbuffer_want (wanted i)) else Refused r.
Definition status v := match v with Refused r => r | Accepted _ => 0 end.
Definition layout := Write.layout request result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
