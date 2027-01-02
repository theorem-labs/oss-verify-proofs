(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition request := GzStateS.gzst.
Definition result := (Z * request)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (g : request) : program := fun hooks => GzPrintf_m.vacate_x hooks g.
Definition layout := @GzipState.Spec.layout request program (fun g => g).
Definition ports := @GzipState.Spec.ports request program (fun g => g).
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
