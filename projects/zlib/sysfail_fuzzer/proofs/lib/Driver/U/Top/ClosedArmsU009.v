(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Zd2ClosedU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepThemesSU_proof LibRepDefUnusedSU_proof
  deflateReset_siteOSU_proof deflatePrime_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_09 AsmArmsU_13 AsmGzCloseU ClosedArmsU003.

Section Arms.
Context {rc : runConstT}.
Lemma clear_U : @AsmArmsU_09.P_09_LR_DEF_HN_CLEAR rc.
Proof. eapply LibRepThemesSU_proof.LR_DEF_HN_CLEAR_ok; low_rep rc. Qed.
Lemma cnt_U : @AsmArmsU_13.P_13_LibRepCur_def_cnt_r2 rc.
Proof. eapply LibRepThemesSU_proof.LibRepCur_def_cnt_r2_ok; low_rep rc. Qed.
Lemma dreset_U : @AsmArmsU_09.P_09_deflateReset_siteOSU rc.
Proof. eapply deflateReset_siteOSU_proof.deflateReset_siteOSU_proof with (srep_def := SDEF) (trep := TREP); low_rep rc. Qed.
Lemma unused_U : @AsmArmsU_09.P_09_LR_DEF_UNUSED rc.
Proof. eapply LibRepDefUnusedSU_proof.LR_DEF_UNUSED_ok; low_rep rc. Qed.
Lemma prime_U : @AsmArmsU_09.P_09_deflatePrime_siteOSU rc.
Proof. eapply deflatePrime_siteOSU_proof.deflatePrime_siteOSU_proof; first [low_rep rc | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd2_prime rc SDEF TREP (@Zd2ClosedU.zd2_closedU rc))]. Qed.

Definition closed_arm_09_U := @AsmArmsU_09.arm_09_U rc unused_U clear_U AsmGzCloseU.kill_U
  ClosedArmsU003.want_def_U ClosedArmsU005.pend_U dreset_U prime_U.
Definition closed_arm_13_U := @AsmArmsU_13.arm_13_U rc clear_U cnt_U AsmGzCloseU.kill_U ClosedArmsU003.want_def_U dreset_U.
End Arms.
