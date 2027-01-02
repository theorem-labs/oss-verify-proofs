(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RewindNativeAU RewindMachineAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Spec Combined.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Definition image := GzipRewind.Combined.image resv RewindNativeAU.GZREWIND_STACK_SAU.
Definition verified : GzipRewind.Spec.contract image :=
  GzipRewind.Combined.lift resv RewindNativeAU.GZREWIND_STACK_SAU (RewindMachineAU.rewind resv).
Definition lower := GzipRewind.Combined.lower resv RewindNativeAU.GZREWIND_STACK_SAU verified.
End Link.
