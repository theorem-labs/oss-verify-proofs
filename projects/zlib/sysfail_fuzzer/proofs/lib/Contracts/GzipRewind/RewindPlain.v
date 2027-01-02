(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRewindPK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Definition image := GzipRewind.Plain.image.
Definition verified : GzipRewind.Spec.contract image :=
  GzipRewind.Plain.lift (GzRewindPK.gzrewind_spec_sK).
Definition lower := GzipRewind.Plain.lower verified.
End Link.
