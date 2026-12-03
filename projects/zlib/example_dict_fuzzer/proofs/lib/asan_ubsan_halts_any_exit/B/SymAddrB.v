(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require SymB.

Ltac symaddr_of e :=
  let v := eval vm_compute in (e)%Z in
  let T := lazymatch goal with |- ?T => T end in
  let T := eval hnf in T in
  lazymatch T with
  | bv ?n => exact (@BV n v (I <: BvWf n v))
  | N => let w := eval vm_compute in (Z.to_N v) in exact w
  | _ => exact v
  end.

Abbreviation symaddr e := (ltac:(symaddr_of e)) (only parsing).
