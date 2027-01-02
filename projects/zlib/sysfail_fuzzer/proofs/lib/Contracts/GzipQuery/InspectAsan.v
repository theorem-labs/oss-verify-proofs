(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzqLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Spec Asan.

Section Link.
Context {rc : runConstT}.

Definition queries op : GzipQuery.Spec.contract (GzipQuery.Asan.image op) op :=
  GzipQuery.Asan.lift GzqLeafPfA.gzeof_stmtSA_proof
    GzqLeafPfA.gztell_stmtSA_proof op.
Definition eof := GzipQuery.Asan.lower_eof (queries GzipQuery.Spec.Eof).
Definition tell := GzipQuery.Asan.lower_tell (queries GzipQuery.Spec.Tell).

Definition errors : GzipError.Spec.contract GzipError.Asan.image :=
  GzipError.Asan.lift GzqLeafPfA.gzerror_stmtSA_proof.
Definition error := GzipError.Asan.lower errors.

Variable seek : TrampSysStmtSA.tramp_sys_lseekSA_stmt.
Definition offsets : GzipOffset.Spec.contract GzipOffset.Asan.image :=
  GzipOffset.Asan.lift (GzqLeafPfA.gzoffset_stmtSA_of_lseek seek).
Definition offset := GzipOffset.Asan.lower offsets.
End Link.
