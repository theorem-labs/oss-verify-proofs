(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipParams Require Spec Ubsan.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2_proof SnprintfDynSUL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompAtCUg GzCompAtU GzDeflInstU
  GzSetparamsWalkU GzErrorSpecDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdBlockNiZcUC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0fU GzF2G8DrainU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmGzCloseU AsmArmsU_38.
Open Scope Z_scope.

Section Setparams.
Context {rc : runConstT}.
Local Ltac bound := repeat split; apply Z.leb_le; vm_compute; reflexivity.

Lemma comp_U : GzCompAtCUg.ZCOMPUC GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D.
Proof.
  eapply GzCompAtCUg.zcomp_at5U_c_general
    with (Di := GzWriteDSU.GZINIT_DEPTH_U) (Ti := 8) (Db := 16576) (Tb := 1).
  - apply AsmGzCloseU.d6_init; bound.
  - eapply GzCompAtU.zcomp_body_at5U_c_inst;
      first [ exact GzDeflInstU.inst_h_drstU | exact GzDeflInstU.inst_h_deflU
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
            | exact SnprintfDynSUL_proof.snprintf_dyn_proofSUL | bound ].
  - bound.
Qed.

Lemma zero_U : GzZrC0fU.ZZEROU GzWriteDSU.GZZERO_DEPTH_U 15.
Proof.
  eapply GzF2G8DrainU.gz_zero_at5U_c' with (Dc := GzWriteDSU.GZCOMP_DEPTH_U)
    (Tc := GzWriteDS.GZCOMP_TICKS_D) (Di := GzWriteDSU.GZINIT_DEPTH_U) (Ti := 8).
  - eapply GzCompAtCUg.zcomp_at5U_of_c; exact comp_U.
  - apply AsmGzCloseU.d6_init; bound.
  - bound.
Qed.

Lemma setparams_U : @AsmArmsU_38.P_38_GZSP rc.
Proof.
  eapply GzSetparamsWalkU.gzsetparams_walkU;
    first [ exact GzWriteRunPf.gz_write_lfr | exact GzCompRunPf.gz_zero_run_fine
          | exact GzCompRunPf.gz_comp_run_bufs | exact zero_U | exact comp_U
          | exact (@ZdBlockNiZcUC.dpt_ni_zcU_closed rc)
          | apply (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e SnprintfDynSUL_proof.snprintf_dyn_proofSUL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e);
            bound ].
Qed.
Definition settings : GzipParams.Spec.contract (GzipParams.Ubsan.image GzSetparamsWalkU.GZSETPARAMS_STACK_SU) :=
  GzipParams.Ubsan.lift _ setparams_U.
Definition arm_38_U := @AsmArmsU_38.arm_38_U rc settings.
End Setparams.
