(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.
Open Scope Z_scope.

Section Callbacks.
Context {I O : Type}.
Variable read : I -> I * list Z.
Variable write : O -> list Z -> O * bool.
Variable remaining : I -> Z.

Record request := input {
  initial : inflate_state; window : arr; null_input : bool; pending : list Z;
  reader : I; writer : O
}.
Definition result := @InfBack.ib_result I O.
Definition available i := zlength (pending i) + remaining (reader i).
Definition model i : result :=
  InfBack.inflateBack_m read write (initial i) (window i)
    (null_input i) (pending i) (reader i) (writer i) (available i).
Definition layout := Write.layout request result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {B : Type} := @Write.agree _ _ B model.
End Callbacks.
