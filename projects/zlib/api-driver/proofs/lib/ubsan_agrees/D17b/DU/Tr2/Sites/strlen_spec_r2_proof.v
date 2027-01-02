(*                              PROOF of the UBSan SITE strlen_spec_r2 (RULING R3.4;                                        ) from the r2 UBSan walks of the
   L1 layer (D17b/DU texts of w2, built on          over the r2 UBSan image,        round l1c). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_strlen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import strlen_spec_r2.

Theorem strlen_spec_r2 : strlen_spec_r2_stmt.
Proof.
  unfold strlen_spec_r2_stmt, strlen_post_r2. exact F_strlen.strlen_spec.
Qed.

Print Assumptions strlen_spec_r2.
