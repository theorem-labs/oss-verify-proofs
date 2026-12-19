(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmClosersP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Spec Plain.

Definition verified {rc : runConstT} : GzipDirect.Spec.contract GzipDirect.Plain.image :=
  GzipDirect.Plain.lift (@AsmClosersP.cl_gzd rc).
