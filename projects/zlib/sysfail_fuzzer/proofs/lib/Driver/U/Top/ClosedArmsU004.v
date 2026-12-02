(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites Require blk_params_pm_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurDef_r2_proof LibRepDef2SU_proof deflateParams_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZCurBridgeU HdNewZSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_04 AsmGzCloseU ClosedArmsU003.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Zd2ClosedU.

Section Arm.
Context {rc : runConstT}.
Ltac cur := first [low_rep rc | exact ZCurBridgeU.SDC | exact ZCurBridgeU.SDCF].
Lemma cells_U : @AsmArmsU_04.P_04_LibRepCur_def_cells_r2 rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok; cur. Qed.
Lemma cur_frame_U : @AsmArmsU_04.P_04_LibRepCur_def_frame_r2 rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok; cur. Qed.
Lemma cur_rdi_U : @AsmArmsU_04.P_04_LibRepCur_def_rdi_r2 rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proof.LibRepCur_def_rdi_r2_ok; cur. Qed.
Lemma dset_U : @AsmArmsU_04.P_04_LR_DEF_HN_SET rc.
Proof. eapply LibRepDef2SU_proof.LR_DEF_HN_SET_ok; cur. Qed.
Lemma dmsg_U : @AsmArmsU_04.P_04_LR_DEF_MSG rc.
Proof. eapply LibRepDef2SU_proof.LR_DEF_MSG_ok; cur. Qed.
Lemma dhdr_U : @AsmArmsU_04.P_04_LR_SLOT_DEFHDR_ZS rc.
Proof. eapply HdNewZSU.lr_slot_defhdr_zs_law; cur. Qed.
Definition closed_arm_04_U := @AsmArmsU_04.arm_04_U rc cells_U cur_frame_U cur_rdi_U dset_U dmsg_U dhdr_U
  (@Zd2ClosedU.zd2_closedU rc) AsmGzCloseU.kill_U ClosedArmsU003.want_def_U
  (deflateParams_siteOSU_proof.deflateParams_siteOSU_proof blk_params_pm_r2_proof.blk_params_pm_r2_proof) ClosedArmsU005.pend_U.
End Arm.
