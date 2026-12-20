(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSeek64PfAK SeekMachineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Spec Results Asan.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).

Definition image := GzipSeek.Asan.image resv GzSeek64PfAK.GZSEEK64_STACK_SA.

Theorem verified op : GzipSeek.Spec.contract (image op).
Proof.
  apply (GzipSeek.Asan.lift resv GzSeek64PfAK.GZSEEK64_STACK_SA op).
  destruct op.
  - exact (SeekMachineA.seek resv).
  - exact (SeekMachineA.seek64 resv).
Qed.

Definition provider := Results.link image verified.
Definition lower := GzipSeek.Asan.lower resv GzSeek64PfAK.GZSEEK64_STACK_SA Spec.Seek (Results.verified provider Spec.Seek).
End Link.
