(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzFlushStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFlush Require Spec Ubsan.
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Keep4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompAtCUg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU AsmGzCloseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_49 ClosedArmsU238.
Open Scope Z_scope.

Section Flush.
Context {rc : runConstT}.

Lemma comp_U : @AsmArmsU_49.P_49_HC rc 8.
Proof.
  eapply GzCompAtCUg.zcomp_at5U_of_c. exact ClosedArmsU238.comp_U.
Qed.

Lemma flush_contract : GzipFlush.Spec.contract (GzipFlush.Ubsan.image GzFlushStackU.GZFLUSH_DEPTH_U).
Proof.
  apply GzipFlush.Ubsan.lift. apply (GzFlushStackU.gzflush_atKU_depthU 8 8).
  - exact comp_U.
  - apply AsmGzCloseU.d6_init; apply Z.leb_le; reflexivity.
  - lia.
  - lia.
Qed.

Lemma arm_49_U : ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 49%N.
Proof.
  eapply AsmArmsU_49.arm_49_U;
    first [exact flush_contract
      | exact (Keep4951S.bud_keep_49S SCU SD SI SG SF)
      | exact (Keep4951S.blk_keep_49S SCU SD SI SG SF)
      | exact hget0_siteSU_proof.hget0_siteSU_proof | exact A_noteGOU.note_siteGSU_proof
      | exact GzCompRunPf.gz_comp_run_L_b | exact GzCompRunPf.gz_zero_run_fine_b | lia].
Qed.
End Flush.
