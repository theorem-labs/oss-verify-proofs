(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SeekNativeAU SeekMachineAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Spec Results Combined.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Definition image := GzipSeek.Combined.image resv (SeekNativeAU.GZSEEK64_STACK_SAU (80 + ABase.AFREE_STACK)%Z).

Theorem verified op : GzipSeek.Spec.contract (image op).
Proof.
  apply (GzipSeek.Combined.lift resv (SeekNativeAU.GZSEEK64_STACK_SAU (80 + ABase.AFREE_STACK)%Z) op).
  destruct op.
  - exact (SeekMachineAU.seek resv).
  - exact (SeekMachineAU.seek64 resv).
Qed.

Definition provider := Results.link image verified.
Definition lower := GzipSeek.Combined.lower resv (SeekNativeAU.GZSEEK64_STACK_SAU (80 + ABase.AFREE_STACK)%Z) Spec.Seek (Results.verified provider Spec.Seek).
End Link.
