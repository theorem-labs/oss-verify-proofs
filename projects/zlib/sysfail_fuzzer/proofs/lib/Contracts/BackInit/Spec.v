(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.

Definition request := Z.
Definition result := (option inflate_state * zstrm * Z)%type.
Definition program := Schedule.program result.
Definition model (i : request) : program := fun hk =>
  InfBack.inflateBackInit_m hk zstrm0 i false.
Definition layout := Hooked.layout request program.
Definition contract (L : layout) := Hooked.contract L model.
Definition call (L : layout) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.
