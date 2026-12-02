(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsethdr_siteOSU_proof HdNewU SrepHaxU cstr_siteO_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HdNewZSU ZtArenaUpU ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Zd2ClosedU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_08 ClosedArmsU003 ClosedArmsU009 ClosedArmsU27 AsmGzCloseU.

Section Arm.
Context {rc : runConstT}.
Lemma hdr_B_U : @AsmArmsU_08.P_08_LR_SLOT_DEFHDR rc.
Proof. eapply HdNewZSU.lr_slot_defhdr_B_law; first [repkit | exact ZtArenaUpU.trep_arena_up_ok]. Qed.
Lemma cstr_U : @AsmArmsU_08.P_08_CSTR rc.
Proof. intros librep F V A; eapply cstr_siteO_SU_proof.cstr_siteO_SU_gen; first [assumption | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof]. Qed.
Lemma sethdr_U : @AsmArmsU_08.P_08_SETH rc.
Proof. eapply dsethdr_siteOSU_proof.dsethdr_siteOSU_proof with (srep_inf := SINF) (hfp := ZtTfpSU.hfp);
  first [exact (@Zd2ClosedU.zd2_closedU rc) | exact HdNewU.HDNEW_T_inst | exact SrepHaxU.SREP_HAX_T_inst]. Qed.
Definition closed_arm_08_U := @AsmArmsU_08.arm_08_U rc ClosedArmsU009.clear_U hdr_B_U ClosedArmsU27.slotw_U
  AsmGzCloseU.kill_U ClosedArmsU003.want_def_U ClosedArmsU009.dreset_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e cstr_U sethdr_U.
End Arm.
