(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmClosersP3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Spec Plain.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipFread.Spec.contract GzipFread.Plain.image :=
  GzipFread.Plain.lift (AsmClosersP3.cl_gzfr rc).
Definition lower := GzipFread.Plain.lower verified.
End Link.
