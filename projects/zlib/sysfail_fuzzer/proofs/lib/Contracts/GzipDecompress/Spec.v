(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBytes Require Export Spec.
Local Open Scope Z_scope.

Inductive output := Buffered | Caller (capacity : Z).
Definition model target fuel (g : gzst) : program := fun hk =>
  match target with
  | Buffered => GzReadFuel.rd_decomp StrError.strerror_m fuel hk g GzReadM.GzToOut (2 * gz_size g)
  | Caller cap => GzReadFuel.rd_decomp StrError.strerror_m fuel hk g GzReadM.GzToUser cap
  end.
Definition contract target f (L : layout) := Ports.contract (ports L) (model target f).
Definition call target f (L : layout) := Ports.call (ports L) (model target f).
Definition shared target f {I : Type} (images : I -> layout) :=
  Ports.shared (model target f) (fun i => ports (images i)).
