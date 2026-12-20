(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenNativeAU GzipDescriptorNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec Combined.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Theorem verified k : GzipOpen.Spec.contract (Combined.image resv k).
Proof.
  apply Combined.lift. destruct k.
  - exact (GzipDescriptorNativeAU.descriptor resv).
  - exact (GzipOpenNativeAU.pathname resv).
Qed.

Definition pathname := Combined.lower resv false (verified false).
Definition descriptor := Combined.lower resv true (verified true).
End Link.
