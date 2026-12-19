(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AsmClosersP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Spec Plain.

Definition verified {rc : runConstT} : GzipUngetc.Spec.contract GzipUngetc.Plain.image :=
  GzipUngetc.Plain.lift (AsmClosersP.cl_gzu rc).
