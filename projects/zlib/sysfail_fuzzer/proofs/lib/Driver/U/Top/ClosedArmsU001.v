(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2_proof keep_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLibDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdC1U ZdRdiProjU ZdRdiBsU ZdPblSmallZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmGzCloseU ClosedArmsU27 AsmArmsU_01 AsmArmsU_02.

Section Arms.
Context {rc : runConstT}.

Lemma zc_U : @AsmArmsU_01.P_01_ZC rc.
Proof.
  apply ZcLibDUE.zc_libDUE_of.
  eapply ZdC1U.c1_ok; first [exact ZdRdiProjU.mi0_zc | exact ZdRdiBsU.bslibv0_zc | exact ZdPblSmallZcU.pbl_small0_ZcU].
Qed.

Lemma keep_U : @AsmArmsU_01.P_01_KEEP rc.
Proof.
  eapply keep_siteOSU_proof.keep_siteOSU_proof.
  - exact (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof LIBU HPU).
  - exact asm_vm.
  - hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_arena_ok; first [repkit | eassumption].
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof.
  - exact (@ClosedArmsU27.slotw_U rc).
Qed.

Definition closed_arm_01_U := @AsmArmsU_01.arm_01_U rc AsmGzCloseU.kill_U zc_U keep_U ClosedArmsU27.keep_file_U.
Definition closed_arm_02_U := @AsmArmsU_02.arm_02_U rc AsmGzCloseU.kill_U zc_U keep_U ClosedArmsU27.keep_file_U.
End Arms.
