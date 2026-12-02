(*                              PROOF of the UBSan SITE towrite_proof_r2 (RULING R3.4;                                          ) from the r2 UBSan walks of the
   L1 layer (D17b/DU texts of w2, built on          over the r2 UBSan image,        round l1c). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import towrite_proof_r2.

Theorem towrite_proof_r2 : towrite_proof_r2_stmt.
Proof.
  exact F_vfprintf.towrite_proof.
Qed.

Print Assumptions towrite_proof_r2.
