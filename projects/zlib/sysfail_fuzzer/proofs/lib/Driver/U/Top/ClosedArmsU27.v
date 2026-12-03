(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU SlotwU RF_free_spec RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_hputLBSU ZdKillP ZiKillP AmKillGzXU KillSUI ZtRepArenaBackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepLawsU ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_25 AsmArmsU_27 AsmGzCloseU.

Section KeepFile.
Context {rc : runConstT}.

Lemma slotw_U : @AsmArmsU_27.P_27_SLOTW rc.
Proof. eapply SlotwU.slotw_okSU; repkit. Qed.


Lemma kill_U : @AsmArmsU_25.P_25_KILL_SU rc.
Proof. exact (@AsmGzCloseU.kill_U rc). Qed.

Definition def_kill_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdKillP.kill_def_P_ok SINF TREP TFP
  ZiLawsU.srep_inf_frame_ok ZiLawsU.srep_inf_map_ok
  ZtRepLawsU.trep_frame_ok ZtRepLawsU.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof.
Definition inf_kill_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZiKillP.kill_inf_P_ok SDEF TREP TFP
  ZdLawsU.srep_def_frame_ok ZdLawsU.srep_def_map_ok
  ZtRepLawsU.trep_frame_ok ZtRepLawsU.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof.
Definition gz_kill_U := AmKillGzXU.am_kill_gzxU SDEF SINF TREP TFP
  ZdLawsU.srep_def_frame_ok ZiLawsU.srep_inf_frame_ok ZtRepLawsU.trep_frame_ok
  ZtRepLawsU.trep_fp_ok ZdLawsU.srep_def_map_ok ZiLawsU.srep_inf_map_ok
  ZtRepLawsU.trep_t_ok ZtTfpSU.tfp_t_ok (@AsmGzCloseU.gzclose_U rc)
  GzCompRunNoWf.gz_comp_run_L_nowf GzCompRunNoWf.gz_comp_run_bufs_nowf
  GzCompRunNoWf.gz_zero_run_fine_nowf.

Lemma keep_file_U : @AsmArmsU_27.P_27_KEEPFILE rc.
Proof.
  eapply A_hputLBSU.pend_laws_keep_viewSU;
    first [ repkit | exact ZtRepArenaBackU.trep_arena_back_ok
          | exact def_kill_U | exact inf_kill_U | exact gz_kill_U ].
Qed.

Definition arm_25_U := @AsmArmsU_25.arm_25_U rc kill_U.
Definition arm_27_U := @AsmArmsU_27.arm_27_U rc slotw_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e keep_file_U.
End KeepFile.
