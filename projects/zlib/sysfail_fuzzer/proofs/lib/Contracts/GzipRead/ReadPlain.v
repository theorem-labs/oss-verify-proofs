(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmClosersP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec Plain.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipRead.Spec.contract GzipRead.Plain.image :=
  GzipRead.Plain.lift (AsmClosersP.cl_gzread rc).
Definition lower := GzipRead.Plain.lower verified.
End Link.
