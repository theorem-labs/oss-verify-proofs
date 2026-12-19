(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRewindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Definition image := GzipRewind.Ubsan.image.
Definition verified : GzipRewind.Spec.contract image :=
  GzipRewind.Ubsan.lift (GzRewindU.gzrewind_spec_sK).
Definition lower := GzipRewind.Ubsan.lower verified.
End Link.
