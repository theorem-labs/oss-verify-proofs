(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Definition queries op : GzipQuery.Spec.contract (GzipQuery.Ubsan.image op) op :=
  GzipQuery.Ubsan.lift GzqLeafPfU.gzeof_stmtSU_proof
    GzqLeafPfU.gztell_stmtSU_proof op.
Definition eof := GzipQuery.Ubsan.lower_eof (queries GzipQuery.Spec.Eof).
Definition tell := GzipQuery.Ubsan.lower_tell (queries GzipQuery.Spec.Tell).

Definition errors : GzipError.Spec.contract GzipError.Ubsan.image :=
  GzipError.Ubsan.lift GzqLeafPfU.gzerror_stmtSU_proof.
Definition error := GzipError.Ubsan.lower errors.

Definition offsets : GzipOffset.Spec.contract GzipOffset.Ubsan.image :=
  GzipOffset.Ubsan.lift GzqLeafPfU.gzoffset_stmtSU_proof.
Definition offset := GzipOffset.Ubsan.lower offsets.
End Link.
