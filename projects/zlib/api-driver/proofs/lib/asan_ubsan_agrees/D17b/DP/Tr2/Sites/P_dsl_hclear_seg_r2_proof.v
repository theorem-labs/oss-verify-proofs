(*                           PROOF of SITE P_dsl_hclear_seg_r2 (RULING R3.4): from D17b/DP/Tr2/Sp/P_hclear.P_dsl_hclear_seg (the
   11-15 walk, r2 vocabulary), by conversion (hclear_list unfolds to the inlined firstn ++ hzero :: skipn).
   Site root by RULING      *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_hclear.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import P_dsl_hclear_seg_r2.

Theorem P_dsl_hclear_seg_r2_proof : P_dsl_hclear_seg_r2_stmt.
Proof. unfold P_dsl_hclear_seg_r2_stmt, P_HCLR_DEFLATE_END_r2, P_HCLR_INFLATE_END_r2. exact P_dsl_hclear_seg. Qed.
Print Assumptions P_dsl_hclear_seg_r2_proof.
