(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseMismatchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Spec Combined.

Theorem verified reader : GzipMismatch.Spec.contract (GzipMismatch.Combined.image reader).
Proof.
  apply GzipMismatch.Combined.lift. destruct reader.
  - exact CloseMismatchAU.r_mismatch.
  - exact CloseMismatchAU.w_mismatch.
Qed.
