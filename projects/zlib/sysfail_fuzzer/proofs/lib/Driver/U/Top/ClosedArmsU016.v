(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require SetUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtTfpSU SrepInfMsgU P_isd_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLibU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepMsg_r2_proof inflatePrime_sitePSU_proof inflateGetDictionary_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmGzCloseU ClosedArmsU27 ClosedArmsU001 ClosedArmsU003
  AsmArmsU_16 AsmArmsU_17 AsmArmsU_19.

Section Arms.
Context {rc : runConstT}.

Lemma islot_U : @AsmArmsU_19.P_19_LR_SLOT_INF rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_inf_ok; first [repkit | exact ClosedArmsU005.dmono_U]. Qed.

Lemma imsg_U : @AsmArmsU_16.P_16_LR_INF_MSG rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok; first [repkit | exact ClosedArmsU005.dmono_U | exact SrepInfMsgU.srep_inf_msg_U]. Qed.

Lemma isetdict_U : @AsmArmsU_16.P_16_ISD rc.
Proof.
  eapply (P_isd_siteSU_proof.P_isd_siteSU_proof LIBU HPU SINF TREP TFP ZtTfpSU.hfp);
    first [exact islot_U | low_rep rc | exact (SetUbsan.set_dictionary OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e)].
Qed.
Definition closed_arm_16_U := @AsmArmsU_16.arm_16_U rc imsg_U AsmGzCloseU.kill_U ClosedArmsU003.want_inf_U isetdict_U.

Lemma igetdict_U : @AsmArmsU_17.P_17_IGD rc.
Proof.
  eapply inflateGetDictionary_siteOSU_proof.inflateGetDictionary_siteOSU_proof with
    (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := ZtTfpSU.hfp);
    first [exact islot_U | low_rep rc | exact ZiLibU.zi_libDU_ok].
Qed.
Definition closed_arm_17_U := @AsmArmsU_17.arm_17_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_inf_U
  igetdict_U ClosedArmsU001.keep_U ClosedArmsU27.keep_file_U.

Lemma iprime_U : @AsmArmsU_19.P_19_IPS rc.
Proof. eapply inflatePrime_sitePSU_proof.inflatePrime_sitePSU_proof; exact BitsUbsan.prime_e. Qed.
Definition closed_arm_19_U := @AsmArmsU_19.arm_19_U rc islot_U AsmGzCloseU.kill_U ClosedArmsU003.want_inf_U iprime_U.
End Arms.
