(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ClearMachineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Spec Asan.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition verified : GzipClear.Spec.contract (GzipClear.Asan.image resv) :=
  GzipClear.Asan.lift resv (ClearMachineA.clear resv).
Definition lower := GzipClear.Asan.lower resv verified.
End Link.
