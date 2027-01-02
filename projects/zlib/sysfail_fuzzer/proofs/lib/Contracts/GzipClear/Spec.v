(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Export Model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition layout := @GzipState.Spec.layout request program (fun g => g).
Definition ports := @GzipState.Spec.ports request program (fun g => g).
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
