(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClearMachineAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Spec Combined.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition verified : GzipClear.Spec.contract (GzipClear.Combined.image resv) :=
  GzipClear.Combined.lift resv (ClearMachineAU.clear resv).
Definition lower := GzipClear.Combined.lower resv verified.
End Link.
