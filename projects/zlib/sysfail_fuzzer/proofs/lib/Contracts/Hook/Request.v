(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule.
Import ListNotations.
Open Scope Z_scope.

Definition denied e := DslState.aef_bit (mask e) (DslState.sched_ext (config e)) (tick e).
Definition consumed e event :=
  mkG (DslBytes.m32 (tick e + 1)) (mask e) (config e) [event].
