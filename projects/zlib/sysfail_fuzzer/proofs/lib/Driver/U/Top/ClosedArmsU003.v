(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP hput_siteSU_proof RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2_proof new_stream_siteA_r2_proof note_msg_siteOSU_proof
  want_def_site_stmtOSU_proof want_inf_site_stmtOSU_proof want_def_tail_stmtOSU_proof want_inf_tail_stmtOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_03 AsmArmsU_05 AsmArmsU_14 AsmArmsU_16 AsmGzCloseU ClosedArmsU0Init.

Section Sites.
Context {rc : runConstT}.
Lemma hput_U : @AsmArmsU_03.P_03_HPUT_SU rc.
Proof. eapply hput_siteSU_proof.hput_siteSU_gen; first [exact asm_frame | exact asm_vm | exact asm_hp_none | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_some_ok]. Qed.

Definition closed_arm_03_U := @AsmArmsU_03.arm_03_U rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof dsl_flag_spec_r2_proof.dsl_flag_spec_r2
  (new_stream_siteA_r2_proof.new_stream_siteA_r2_proof LIBU HPU) ClosedArmsU0Init.dinit_U
  A_noteGOU.note_siteGSU_proof note_msg_siteOSU_proof.note_msg_siteOSU_proof hput_U.

Definition closed_arm_14_U := @AsmArmsU_14.arm_14_U rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
  ClosedArmsU0Init.iinit2_U ClosedArmsU0Init.iinit_U AsmGzCloseU.kill_U.

Local Ltac want_leaf := first [exact asm_frame | exact asm_vm | exact asm_kinds
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
  | exact A_noteGOU.note_siteGSU_proof | exact ClosedArmsU0Init.dinit_U | exact ClosedArmsU0Init.iinit2_U
  | exact (new_stream_siteA_r2_proof.new_stream_siteA_r2_proof LIBU HPU)
  | solve [hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_arena_ok; first [repkit | eassumption]] ].

Lemma want_def_U : @AsmArmsU_05.P_05_WD rc.
Proof.
  eapply want_def_site_stmtOSU_proof.want_def_site_stmtOSU_proof;
    first [want_leaf | eapply want_def_tail_stmtOSU_proof.want_def_tail_stmtOSU_proof; want_leaf].
Qed.

Lemma want_inf_U : @AsmArmsU_16.P_16_WI rc.
Proof.
  eapply want_inf_site_stmtOSU_proof.want_inf_site_stmtOSU_proof;
    first [want_leaf | eapply want_inf_tail_stmtOSU_proof.want_inf_tail_stmtOSU_proof; want_leaf].
Qed.
End Sites.
