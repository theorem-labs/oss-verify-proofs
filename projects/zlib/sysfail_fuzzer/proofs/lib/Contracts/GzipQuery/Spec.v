(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Inspect.
Open Scope Z_scope.

Inductive operation := Eof | Tell.
Record stream := fields { mode : Z; past : Z; position : Z; skip : Z }.
Definition request := option stream.
Definition model (op : operation) (i : request) :=
  match op, i with
  | Eof, None => 0
  | Tell, None => -1
  | Eof, Some s => if mode s =? GZ_READ then past s else 0
  | Tell, Some s =>
      if (mode s =? GZ_READ) || (mode s =? GZ_WRITE)
      then position s + (if past s =? 0 then skip s else 0) else -1
  end.

Definition layout := Write.layout request Z.
Definition contract (L : layout) op := Write.contract L (model op).
Definition call (L : layout) op := Inspect.call L (model op).
Definition agree op {I : Type} := @Write.agree _ _ I (model op).
