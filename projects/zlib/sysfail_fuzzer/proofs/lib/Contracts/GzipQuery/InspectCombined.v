(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Spec Combined.

Section Link.
Context {rc : runConstT}.

Definition queries op : GzipQuery.Spec.contract (GzipQuery.Combined.image op) op :=
  GzipQuery.Combined.lift GzqLeafPfAU.gzeof_stmtSAU_proof
    GzqLeafPfAU.gztell_stmtSAU_proof op.
Definition eof := GzipQuery.Combined.lower_eof (queries GzipQuery.Spec.Eof).
Definition tell := GzipQuery.Combined.lower_tell (queries GzipQuery.Spec.Tell).

Definition errors : GzipError.Spec.contract GzipError.Combined.image :=
  GzipError.Combined.lift GzqLeafPfAU.gzerror_stmtSAU_proof.
Definition error := GzipError.Combined.lower errors.

Variable seek : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.
Definition offsets : GzipOffset.Spec.contract GzipOffset.Combined.image :=
  GzipOffset.Combined.lift (GzqLeafPfAU.gzoffset_stmtSAU_of_lseek seek).
Definition offset := GzipOffset.Combined.lower offsets.
End Link.
