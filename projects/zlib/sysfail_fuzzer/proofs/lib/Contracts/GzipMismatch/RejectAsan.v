(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CloseMismatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Spec Asan.

Theorem verified reader : GzipMismatch.Spec.contract (GzipMismatch.Asan.image reader).
Proof.
  apply GzipMismatch.Asan.lift. destruct reader.
  - exact CloseMismatchA.r_mismatch.
  - exact CloseMismatchA.w_mismatch.
Qed.
