(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenNativeA GzipDescriptorNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec Asan.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Theorem verified k : GzipOpen.Spec.contract (Asan.image resv k).
Proof.
  apply Asan.lift. destruct k.
  - exact (GzipDescriptorNativeA.descriptor resv).
  - exact (GzipOpenNativeA.pathname resv).
Qed.

Definition pathname := Asan.lower resv false (verified false).
Definition descriptor := Asan.lower resv true (verified true).
End Link.
