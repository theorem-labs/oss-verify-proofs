(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcWRKP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec Plain ReadPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Spec Plain.
Local Open Scope Z_scope.

Lemma asm_d41_read : GzRocDS.GZREAD_DEPTH_P + 32 <= GzRocDS.GZGETC_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d41_err : GzWriteDS.GZERROR_DEPTH_P + 32 <= GzRocDS.GZGETC_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.

Section Link.
Context {rc : runConstT}.
Definition verify (read : GzipRead.Spec.contract GzipRead.Plain.image) :
    GzipGetc.Spec.contract GzipGetc.Plain.image :=
  GzipGetc.Plain.lift (GzGetcWRKP.gzgetc_WRK_C GzRocDS.GZGETC_DEPTH_P
    asm_d41_read asm_d41_err (GzipRead.Plain.lower read)).
Definition verified := verify ReadPlain.verified.
End Link.
