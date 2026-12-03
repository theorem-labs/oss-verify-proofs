(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dcopy_call_siteSU_proof zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdCopyClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU0Init.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_12 AsmGzCloseU ClosedArmsU003.
Section Arm.
Context {rc : runConstT}.
Lemma zalloc_U : @AsmArmsU_12.P_12_ZA rc.
Proof. eapply (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof LIBU HPU);
  first [exact asm_frame | exact asm_vm | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
  | solve [hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_arena_ok; first [repkit | eassumption]]]. Qed.
Lemma copy_U : @AsmArmsU_12.P_12_DC rc.
Proof.
  eapply dcopy_call_siteSU_proof.dcopy_call_siteSU_proof;
    first [init_premise rc | exact (ZdCopyClosedUE.copy_closedU_e rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
      ZdDeqCopy14U.deqs_flip_dcpy14 ZdRdiCopy14U.rdi_dcpy14 ZdDeqCopy14U.ph_of_deqs_flip)].
Qed.
Definition closed_arm_12_U := @AsmArmsU_12.arm_12_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_def_U zalloc_U copy_U.
End Arm.
