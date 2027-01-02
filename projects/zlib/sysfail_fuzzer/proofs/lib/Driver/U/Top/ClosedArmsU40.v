(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Spec Ubsan.
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_40 AsmArmsU_41 AsmArmsU_42 AsmArmsU_43 AsmArmsU_44
  AsmArmsU_45 AsmArmsU_46 AsmArmsU_47 AsmArmsU_48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzRdS KeepGzWrS KeepGzMiscS ZArmsFactsS44_58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdRunWC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU GzRepsCWQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU A_reportGOU AmKillGzXU_lib LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU_proof stage_sitePSU_io_proof dsl_flag_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require ZtErrnoRngU.

Section Arms.
Context {rc : runConstT}.

Local Ltac keep_read :=
  first [eapply KeepGzRdS.bud_keep_rdS | eapply KeepGzRdS.blk_keep_rdS]; lia.

Lemma arm_40_U (fread : AsmArmsU_40.P_40_GZFR) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 40%N.
Proof.
  apply AsmArmsU_40.arm_40_U.
  - keep_read.
  - keep_read.
  - exact A_noteGOU.note_siteGSU_proof.
  - exact A_reportGOU.report_siteGPSU_proof.
  - exact fread.
  - exact AmKillGzXU_lib.GZ_HINV_CLOSEOK_CU.
Qed.

Lemma arm_41_U (getc : AsmArmsU_41.P_41_GZG) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 41%N.
Proof.
  apply AsmArmsU_41.arm_41_U.
  - keep_read.
  - keep_read.
  - exact A_noteGOU.note_siteGSU_proof.
  - exact getc.
  - exact GzRdRunWC.gzgetc_runK.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZEA_inst.
  - exact AmKillGzXU_lib.GZ_HINV_CLOSEOK_CU.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZSZ0_inst.
  - exact ZtErrnoRngU.errno_rng_of_ztinvU.
Qed.

Lemma arm_42_U (ungetc : AsmArmsU_42.P_42_GZU) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 42%N.
Proof.
  apply AsmArmsU_42.arm_42_U.
  - keep_read.
  - keep_read.
  - exact A_noteGOU.note_siteGSU_proof.
  - exact ungetc.
  - exact AmKillGzXU_lib.GZ_HINV_CLOSEOK_CU.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZEA_inst.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCWQ.GZSZ0_inst.
  - exact ZtErrnoRngU.errno_rng_of_ztinvU.
  - exact GzRdRunWC.gzungetc_runK.
Qed.

Lemma arm_43_U (gets : AsmArmsU_43.P_43_GZGETS) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 43%N.
Proof. apply AsmArmsU_43.arm_43_U; [keep_read | keep_read | exact gets]. Qed.

Lemma arm_44_U (write : GzipPublic.Spec.contract GzipPublic.Ubsan.image) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 44%N.
Proof.
  apply AsmArmsU_44.arm_44_U.
  - exact (KeepGzWrS.bud_keep_44S SCU SD SI SG SF).
  - exact (KeepGzWrS.blk_keep_44S SCU SD SI SG SF).
  - exact hget0_siteSU_proof.hget0_siteSU_proof.
  - eapply stage_sitePSU_io_proof.stage_sitePSU_io_gen;
      first [exact asm_frame_s | exact asm_vm | exact asm_bytes | exact asm_kinds | exact asm_hp_none].
  - exact dsl_flag_spec_r2_proof.dsl_flag_spec_r2.
  - exact A_noteGOU.note_siteGSU_proof.
  - exact (GzipPublic.Ubsan.lower write).
Qed.

Definition arm_45_U (fwrite : AsmArmsU_45.P_45_GZFWRITE) :=
  @AsmArmsU_45.arm_45_U rc fwrite ZArmsFactsS44_58.put_fwrite_run.
Definition arm_46_U (putc : AsmArmsU_46.P_46_GZPUTC) :=
  @AsmArmsU_46.arm_46_U rc putc ZArmsFactsS44_58.put_putc_run.
Definition arm_47_U := @AsmArmsU_47.arm_47_U rc.

Lemma arm_48_U (print_call : AsmArmsU_48.P_48_GZPRINTF) :
  ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 48%N.
Proof.
  apply AsmArmsU_48.arm_48_U.
  - exact (KeepGzMiscS.bud_keep_gz48S SCU SD SI SG SF).
  - exact (KeepGzMiscS.blk_keep_gz48S SCU SD SI SG SF).
  - exact hget0_siteSU_proof.hget0_siteSU_proof.
  - exact A_noteGOU.note_siteGSU_proof.
  - exact print_call.
  - intros F m m' [_ [_ locale]] pres. eapply LocalePresSU.LOCALE_OK_presSU; eassumption.
Qed.
End Arms.
