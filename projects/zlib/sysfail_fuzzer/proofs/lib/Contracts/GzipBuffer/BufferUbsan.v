(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzBufferWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipBuffer.Spec.contract GzipBuffer.Ubsan.image :=
  GzipBuffer.Ubsan.lift GzBufferWalkSU.gzbuffer_walkU.
Definition lower := GzipBuffer.Ubsan.lower verified.
End Link.
