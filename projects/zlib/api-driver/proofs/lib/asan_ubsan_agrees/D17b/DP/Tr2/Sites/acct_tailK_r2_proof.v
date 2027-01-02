(*                           PROOF of the SITE acct_tailK_r2 (RULING R3.4;                                    ), row P_H1_ACCT,
   from       's r2 library modules D17b/DP/Tr2/Sp/P_tails.v and D17b/DP/Tr2/Sp/P_infO_lib.v (the 11-15 P_tails / P_infO_lib /
   P_arm_lib.acct_postL proofs at the r2 offsets). Each theorem has the Section-hypothesis name a segment uses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_tails P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.

Theorem cnt_ok_r2 : cnt_ok_r2_stmt.             Proof. exact P_tails.cnt_ok. Qed.
Theorem cnt_skip_r2 : cnt_skip_r2_stmt.         Proof. exact P_tails.cnt_skip. Qed.
Theorem cnt_liberr_r2 : cnt_liberr_r2_stmt.     Proof. exact P_tails.cnt_liberr. Qed.
Theorem tail_rc0_r2 : tail_rc0_r2_stmt.         Proof. exact P_tails.tail_rc0. Qed.
Theorem tail_rc0_s3_r2 : tail_rc0_s3_r2_stmt.   Proof. exact P_tails.tail_rc0_s3. Qed.
Theorem tail_rc1_r2 : tail_rc1_r2_stmt.         Proof. exact P_tails.tail_rc1. Qed.
Theorem tail_rc2_r2 : tail_rc2_r2_stmt.         Proof. exact P_tails.tail_rc2. Qed.
Theorem tail_generic_r2 : tail_generic_r2_stmt. Proof. exact P_tails.tail_generic. Qed.
Theorem og_t3788_r2 : og_t3788_r2_stmt.         Proof. exact P_infO_lib.og_t3788. Qed.
Theorem og_t3788b_r2 : og_t3788b_r2_stmt.       Proof. exact P_infO_lib.og_t3788b. Qed.
Theorem og_t3788c_r2 : og_t3788c_r2_stmt.       Proof. exact P_infO_lib.og_t3788c. Qed.
Theorem og_t26c0_r2 : og_t26c0_r2_stmt.         Proof. exact P_infO_lib.og_t26c0. Qed.
Theorem tail_rc1_hn_r2 : tail_rc1_hn_r2_stmt.   Proof. exact P_infO_lib.tail_rc1_hn. Qed.
Theorem acct_from_tailK_r2 {rc : runConstT} : forall librep hp, acct_from_tailK_r2_stmt librep hp.
Proof. exact P_infO_lib.acct_from_tailK. Qed.
(* Print Assumptions (run in       's check file, kept out of this text for    's 2 s sentence gate): kernel primitives only
   (PrimInt63 int sub ltb lsr lsl lor leb land eqb, PrimString string length get, PrimArray array). *)
