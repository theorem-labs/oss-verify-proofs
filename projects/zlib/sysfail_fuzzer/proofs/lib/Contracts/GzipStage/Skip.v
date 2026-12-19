(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Import Spec.

Definition run f turns (g : request) : program := fun hooks =>
  GzReadM.gz_skip_m StrError.strerror_m (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
    hooks turns f g.
Definition contract f turns (L : layout) := Ports.contract (ports L) (run f turns).
Definition call f turns (L : layout) := Ports.call (ports L) (run f turns).
Definition shared f turns {I : Type} (images : I -> layout) :=
  Ports.shared (run f turns) (fun i => ports (images i)).
