(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqLeafPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOffset Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Definition queries op : GzipQuery.Spec.contract (GzipQuery.Plain.image op) op :=
  GzipQuery.Plain.lift GzqLeafPf.gzeof_stmtPS_proof
    GzqLeafPf.gztell_stmtPS_proof op.
Definition eof := GzipQuery.Plain.lower_eof (queries GzipQuery.Spec.Eof).
Definition tell := GzipQuery.Plain.lower_tell (queries GzipQuery.Spec.Tell).

Definition errors : GzipError.Spec.contract GzipError.Plain.image :=
  GzipError.Plain.lift GzqLeafPf.gzerror_stmtPS_proof.
Definition error := GzipError.Plain.lower errors.

Definition offsets : GzipOffset.Spec.contract GzipOffset.Plain.image :=
  GzipOffset.Plain.lift GzqLeafPf.gzoffset_stmtPS_proof.
Definition offset := GzipOffset.Plain.lower offsets.
End Link.
