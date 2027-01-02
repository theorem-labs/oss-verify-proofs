(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Spec Plain.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipBuffer.Spec.contract GzipBuffer.Plain.image :=
  GzipBuffer.Plain.lift GzBufferWalkP.gzbuffer_walk.
Definition lower := GzipBuffer.Plain.lower verified.
End Link.
