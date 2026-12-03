(*                                for        (                     ;         R3.4,    ,    ): PROOF of the UBSan (DU) SITE
   acct_tailK_r2 (                                , md5         ), row P_H1_ACCT, from the DU library modules
   D17b/DU/Tr2/Sp/P_tails.v and D17b/DU/Tr2/Sp/P_infO_lib.v (the DU twins of       's DP texts). Same form as       's plain
                                        each theorem has the Section-hypothesis name a segment uses. Print Assumptions: in the
   check text Chk_acct_du.v (RULING    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_tails P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.

Theorem cnt_ok_r2 : cnt_ok_r2_stmt.             Proof. exact P_tails.cnt_ok. Qed.
Theorem cnt_skip_r2 : cnt_skip_r2_stmt.         Proof. exact P_tails.cnt_skip. Qed.
Theorem cnt_liberr_r2 : cnt_liberr_r2_stmt.     Proof. exact P_tails.cnt_liberr. Qed.
Theorem tail_generic_r2 : tail_generic_r2_stmt. Proof. exact P_tails.tail_generic. Qed.
Theorem og_t3788_r2 : og_t3788_r2_stmt.         Proof. exact P_infO_lib.og_t3788. Qed.
Theorem og_t292c_r2 : og_t292c_r2_stmt.         Proof. exact P_infO_lib.og_t292c. Qed.
Theorem og_t2930_r2 : og_t2930_r2_stmt.         Proof. exact P_infO_lib.og_t2930. Qed.
Theorem og_t2934_r2 : og_t2934_r2_stmt.         Proof. exact P_infO_lib.og_t2934. Qed.
Theorem acct_from_tailK_r2 {rc : runConstT} : forall librep hp, acct_from_tailK_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_from_tailK. Qed.
