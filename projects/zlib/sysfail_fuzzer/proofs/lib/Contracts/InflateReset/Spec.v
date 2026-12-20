(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.

Inductive mode := Reset | Reset2 (windowBits : Z).
Record input := args { initial : inflate_state; stream : zstrm; operation : mode }.
Definition result := (inflate_state * zstrm * Z)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  match operation i with
  | Reset => InflateSync.inflateResetH_m hk (initial i) (stream i)
  | Reset2 w => InflateApi2.inflateReset2_m hk (initial i) (stream i) w
  end.
Definition layout := Hooked.layout input program.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.
