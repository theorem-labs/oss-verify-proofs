(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RewindNativeA RewindMachineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Spec Asan.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Definition image := GzipRewind.Asan.image resv RewindNativeA.GZREWIND_STACK_SA.
Definition verified : GzipRewind.Spec.contract image :=
  GzipRewind.Asan.lift resv RewindNativeA.GZREWIND_STACK_SA (RewindMachineA.rewind resv).
Definition lower := GzipRewind.Asan.lower resv RewindNativeA.GZREWIND_STACK_SA verified.
End Link.
