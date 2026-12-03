(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import towrite_proof_r2.

Theorem towrite_proof_r2 : towrite_proof_r2_stmt.
Proof.
  exact F_vfprintf.towrite_proof.
Qed.

Print Assumptions towrite_proof_r2.
