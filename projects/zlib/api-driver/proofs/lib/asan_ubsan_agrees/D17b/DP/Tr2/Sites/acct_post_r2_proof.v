(*                           PROOF of the SITE acct_post_r2 (RULING R3.4;                                   ), row P_H1_ACCT,
   from       's r2 library module D17b/DP/Tr2/Sp/P_infO_lib.v. Each theorem has the Section-hypothesis name a segment uses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.

Theorem acct_post_generic_r2 {rc : runConstT} : forall librep hp, acct_post_generic_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_generic. Qed.
Theorem acct_post_cnt_r2 {rc : runConstT} : forall librep hp, acct_post_cnt_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_cnt. Qed.
Theorem acct_post_rc0_r2 {rc : runConstT} : forall librep hp, acct_post_rc0_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_rc0. Qed.
Theorem acct_post_rc1hn_r2 {rc : runConstT} : forall librep hp, acct_post_rc1hn_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_rc1hn. Qed.
Theorem acct_post_t26c0_r2 {rc : runConstT} : forall librep hp, acct_post_t26c0_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t26c0. Qed.
Theorem acct_post_t3788_r2 {rc : runConstT} : forall librep hp, acct_post_t3788_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t3788. Qed.
Theorem acct_post_t3788b_r2 {rc : runConstT} : forall librep hp, acct_post_t3788b_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t3788b. Qed.
Theorem acct_post_t3788c_r2 {rc : runConstT} : forall librep hp, acct_post_t3788c_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_post_t3788c. Qed.
(* Print Assumptions (run in       's check file, kept out of this text for    's 2 s sentence gate): kernel primitives only
   (PrimInt63 int sub ltb lsr lsl lor leb land eqb, PrimString string length get, PrimArray array). *)
