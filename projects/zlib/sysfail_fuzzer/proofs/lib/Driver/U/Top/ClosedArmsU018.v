(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require IhdrpU ZtHrepU ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require infhdr_siteOSU_proof HdNewU HdUpdU SrepHaxU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiGetHeaderUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_18 ClosedArmsU27 AsmGzCloseU ClosedArmsU003.

Section Arm.
Context {rc : runConstT}.
Lemma ihslot_U : @AsmArmsU_18.P_18_LR_SLOT_INFHDR rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_infhdr_ok; first [repkit | exact ClosedArmsU005.dmono_U]. Qed.
Lemma ihdrp_U : @AsmArmsU_18.P_18_IHDRP rc.
Proof. eapply IhdrpU.ihdrp_ok; first [repkit | exact ClosedArmsU005.dmono_U]. Qed.
Lemma ihdr_U : @AsmArmsU_18.P_18_IHS rc.
Proof.
  eapply infhdr_siteOSU_proof.infhdr_siteOSU_proof with
    (srep_def := SDEF) (hfp := ZtTfpSU.hfp) (hrepH := ZtHrepU.hrep) (hfpH := ZtHrepU.hfp);
    first [exact HdNewU.HDNEW_T_inst | exact HdUpdU.HDUPD_T_inst | exact SrepHaxU.SREP_HAX_T_inst
          | exact ZiGetHeaderUE.getheader_U_e].
Qed.
Definition closed_arm_18_U := @AsmArmsU_18.arm_18_U rc ihslot_U ClosedArmsU27.slotw_U ihdrp_U
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e AsmGzCloseU.kill_U ClosedArmsU003.want_inf_U ihdr_U.
End Arm.
