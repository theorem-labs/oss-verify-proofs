(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmCloserGzsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Spec Plain.

Definition verified {rc : runConstT} : GzipGets.Spec.contract GzipGets.Plain.image :=
  GzipGets.Plain.lift (AsmCloserGzsP.cl_gzs rc).
