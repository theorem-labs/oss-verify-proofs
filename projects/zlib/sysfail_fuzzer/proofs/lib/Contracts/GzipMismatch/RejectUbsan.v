(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Spec Ubsan.

Definition image :=
  GzipMismatch.Ubsan.image GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.

Theorem verified reader : GzipMismatch.Spec.contract (image reader).
Proof.
  apply GzipMismatch.Ubsan.lift. destruct reader.
  - apply GzCloseLeafPfU.gzclose_r_mis_walkU.
  - apply GzCloseLeafPfU.gzclose_w_mis_walkU.
Qed.
