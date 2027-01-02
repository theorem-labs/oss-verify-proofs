(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzBufferWalkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Spec Asan.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipBuffer.Spec.contract GzipBuffer.Asan.image :=
  GzipBuffer.Asan.lift GzBufferWalkSA.gzbuffer_walkA.
Definition lower := GzipBuffer.Asan.lower verified.
End Link.
