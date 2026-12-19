(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkTopU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Spec Results Ubsan.

Section Link.
Context {rc : runConstT}.

Definition image := GzipSeek.Ubsan.image.

Theorem verified op : GzipSeek.Spec.contract (image op).
Proof.
  apply (GzipSeek.Ubsan.lift op).
  destruct op.
  - exact (GzSkTopU.gzseek_spec_sUK).
  - exact (GzSkTopU.gzseek64_spec_sUK).
Qed.

Definition provider := Results.link image verified.
Definition lower := GzipSeek.Ubsan.lower Spec.Seek (Results.verified provider Spec.Seek).
End Link.
