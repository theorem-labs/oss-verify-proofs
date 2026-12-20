(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWriteCInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Plain.

Section Link.
Context {rc : runConstT}.
Definition verified : GzipWrite.Spec.contract GzipWrite.Plain.image :=
  GzipWrite.Plain.lift (@GzWriteCInstP.gz_write_stmtPc_concP rc).
Definition lower := GzipWrite.Plain.lower verified.
End Link.
