(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.
Open Scope Z_scope.

Inductive message := Null | OutOfMemory | Empty | Current.
Record request := inputs {
  present : bool; mode : Z; code : Z; has_message : bool; wants_code : bool
}.
Definition result := (message * option Z)%type.

Definition model (i : request) : result :=
  if present i && ((mode i =? GZ_READ) || (mode i =? GZ_WRITE)) then
    (if code i =? -4 then OutOfMemory else if has_message i then Current else Empty,
     if wants_code i then Some (code i) else None)
  else (Null, None).

Definition layout := Write.layout request result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
