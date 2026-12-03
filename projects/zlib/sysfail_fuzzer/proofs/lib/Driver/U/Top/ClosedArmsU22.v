(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCur_r2_proof LibRepMsg_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require SrepInfMsgU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_22 ClosedArmsU21 ClosedArmsU27 ClosedArmsU22Site.

Section SyncArm.
Context {rc : runConstT}.
Lemma inf_msg_U : @AsmArmsU_22.P_22_LR_INF_MSG rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok; first [repkit | exact SrepInfMsgU.srep_inf_msg_U]. Qed.
Lemma cur_cells_U : @AsmArmsU_22.P_22_LibRepCur_inf_cells_r2 rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.LibRepCur_inf_cells_r2_ok; exact ZiLawsU.srep_inf_cur_ok. Qed.
Lemma cur_frame_U : @AsmArmsU_22.P_22_LibRepCur_inf_frame_r2 rc.
Proof.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.LibRepCur_inf_frame_r2_ok;
    try first [repkit | exact ZiLawsU.srep_inf_cur_ok].
  intros m m' L ha pv z st Hrep keep current.
  eapply ZiLawsU.srep_inf_cur_frame_ok; [exact Hrep | | exact current].
  intros a [[stream outside] | blocks]; apply keep; [left; split; [exact stream|] | right; exact blocks].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP, ZdLawsU.cur_ivl in *.
  lia.
Qed.
Definition arm_22_U := @AsmArmsU_22.arm_22_U rc ClosedArmsU27.kill_U
  ClosedArmsU21.want_inf_U ClosedArmsU22Site.sync_site_U cur_cells_U cur_frame_U inf_msg_U.
End SyncArm.
