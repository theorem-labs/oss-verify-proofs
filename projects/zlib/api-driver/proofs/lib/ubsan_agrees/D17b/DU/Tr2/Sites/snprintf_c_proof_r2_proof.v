(*                              PROOF of the UBSan SITE snprintf_c_proof_r2 (RULING R3.4;                                             ) from the r2 UBSan walks of the
   L1 layer (D17b/DU texts of w2, built on          over the r2 UBSan image,        round l1c). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import snprintf_c_proof_r2.

Theorem snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt.
Proof.
  exact Pf_iface.snprintf_c_proof.
Qed.

(*              [Print Assumptions snprintf_c_proof_r2] runs in       's check file ChkL1Sites.v, not here (     gate). *)
