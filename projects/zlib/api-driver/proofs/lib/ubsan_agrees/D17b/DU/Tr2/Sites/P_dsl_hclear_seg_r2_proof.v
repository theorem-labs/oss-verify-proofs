(*                                 PROOF of SITE P_dsl_hclear_seg_r2, the UBSan (DU) twin (        R3.4,    ,    ; for       , the
   owner): from D17b/DU/Tr2/Sp/U_hclear.dsl_hclear_seg (           's r2 port for       , md5                  the 11-15 w2
   D17b/DU/Sp/U_hclear.v walk with the import USpVm -> D17b.DU.Tr2.PSpFrame), by conversion (hclear_list unfolds to the inlined
   firstn ++ hzero :: skipn; U_DSL_HCLEAR / U_DEFLATE_END / U_INFLATE_END are the same AddrU symbols). As       's plain twin
   sites/P_dsl_hclear_seg_r2_proof.v. Site root by RULING          *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import U_hclear.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import P_dsl_hclear_seg_r2.

Theorem P_dsl_hclear_seg_r2_proof : P_dsl_hclear_seg_r2_stmt.
Proof. unfold P_dsl_hclear_seg_r2_stmt, P_HCLR_DEFLATE_END_r2, P_HCLR_INFLATE_END_r2. exact dsl_hclear_seg. Qed.
Print Assumptions P_dsl_hclear_seg_r2_proof.
