(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Borrow Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.

Record input := args { initial : inflate_state; stream : zstrm; bytes : list Z }.
Definition result := (inflate_state * ZRet)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  InflateSync.V14.inflateSync_m ivar_16 hk (initial i) (mkZCall (bytes i) 0 (stream i)).
Definition layout := @Borrow.layout input program bytes.
Definition ports := @Borrow.ports input program bytes.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Borrow.call bytes L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
