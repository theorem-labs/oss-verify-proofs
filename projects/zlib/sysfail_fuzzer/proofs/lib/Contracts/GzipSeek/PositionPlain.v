(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkTopK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Spec Results Plain.

Section Link.
Context {rc : runConstT}.

Definition image := GzipSeek.Plain.image.

Theorem verified op : GzipSeek.Spec.contract (image op).
Proof.
  apply (GzipSeek.Plain.lift op).
  destruct op.
  - exact (GzSkTopK.gzseek_spec_sK).
  - exact (GzSkTopK.gzseek64_spec_sK).
Qed.

Definition provider := Results.link image verified.
Definition lower := GzipSeek.Plain.lower Spec.Seek (Results.verified provider Spec.Seek).
End Link.
