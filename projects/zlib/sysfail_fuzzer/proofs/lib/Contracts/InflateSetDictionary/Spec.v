(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Borrow Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.

Record input := args { initial : inflate_state; stream : zstrm; dictionary : list Z }.
Definition result := (inflate_state * ZRet)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  Inflate.inflateSetDictionary_m hk (initial i) (mkZCall nil 0 (stream i)) (dictionary i).
Definition layout := @Borrow.layout input program dictionary.
Definition ports := @Borrow.ports input program dictionary.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Borrow.call dictionary L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
