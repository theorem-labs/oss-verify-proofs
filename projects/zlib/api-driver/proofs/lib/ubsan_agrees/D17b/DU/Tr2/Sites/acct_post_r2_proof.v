(*                                for        (                     ;         R3.4,    ,    ): PROOF of the UBSan (DU) SITE
   acct_post_r2 (                               , md5         ), row P_H1_ACCT, from the DU library module
   D17b/DU/Tr2/Sp/P_infO_lib.v. Same form as       's plain                                     each theorem has the
   Section-hypothesis name a segment uses. Print Assumptions: in the check text Chk_acct_du.v (RULING    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.

Theorem acct_post_generic_r2 {rc : runConstT} : forall librep hp, acct_post_generic_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_generic. Qed.
Theorem acct_post_t3788_r2 {rc : runConstT} : forall librep hp, acct_post_t3788_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t3788. Qed.
Theorem acct_post_t292c_r2 {rc : runConstT} : forall librep hp, acct_post_t292c_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t292c. Qed.
Theorem acct_post_t2930_r2 {rc : runConstT} : forall librep hp, acct_post_t2930_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t2930. Qed.
Theorem acct_post_t2934_r2 {rc : runConstT} : forall librep hp, acct_post_t2934_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t2934. Qed.
