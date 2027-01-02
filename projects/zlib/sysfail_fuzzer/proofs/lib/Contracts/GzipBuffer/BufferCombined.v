(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzBufferWalkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Spec Combined.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipBuffer.Spec.contract GzipBuffer.Combined.image :=
  GzipBuffer.Combined.lift GzBufferWalkSAU.gzbuffer_walkAU.
Definition lower := GzipBuffer.Combined.lower verified.
End Link.
