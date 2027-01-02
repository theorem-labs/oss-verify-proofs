(*                                 PROOF of SITE hset_siteA_r2 (UBSan only;         R3.4,    ,    ; for       , the owner;
                        , sites/du/hset_siteA_r2.TAKEN): from D17b/DU/Tr2/Sp/A_hset.hset_siteA (the r2 port of the 11-15 UBSan
   site, graded         D17b/DU/Sp/A_hset.v l.53-70, over the r2 walk D17b/DU/Tr2/Sp/H_hset.dsl_hset_spec), by conversion
   (A_hset.hset_c unfolds to the inlined VmCells.set_h c (set_nth ..); U_DSL_HSET and P_DSL_HSET_r2 are both AddrU.f_dsl_hset).
   As       's sites/P_dsl_hclear_seg_r2_proof.v. Site root by                  *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hset A_hset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import hset_siteA_r2.

Theorem hset_siteA_r2_proof : forall hp, hset_siteA_r2_stmt hp.
Proof. intros hp. unfold hset_siteA_r2_stmt, P_DSL_HSET_r2. exact (hset_siteA hp). Qed.
Print Assumptions hset_siteA_r2_proof.
