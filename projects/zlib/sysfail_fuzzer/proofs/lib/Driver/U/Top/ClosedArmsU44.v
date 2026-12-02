(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteSUc GzCallConcU GzReadFrameHU GzRepsC GzWriteDSU RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2_proof SnprintfDynSUL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorSpecDSU GzwriteProofSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_44 ClosedArmsU40.

Section Write.
Context {rc : runConstT}.

Definition write_U_stmt : Prop :=
  @GzWriteSUc.gz_write_stmtU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
    GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
    GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.

Lemma gzwrite_U (write : write_U_stmt) : AsmArmsU_44.P_44_GZWRITE.
Proof.
  eapply GzwriteProofSU.gzwrite_proofU with (str_out := fun _ _ => True)
    (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U).
  all: first [ exact write | exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU
  | exact GzCallConcU.gzc_rauxv_frameU | exact GzCallConcU.gzc_sched_frameU
  | exact GzCallConcU.gzc_sched_belowU | exact GzCallConcU.gzc_rpres_stkU
  | exact GzCallConcU.gzc_rpres_weakenU | exact LibBlkMap.bmap_In
  | exact GzReadFrameHU.gz_defrepC_heap_frame | exact GzReadFrameHU.gz_infrepC_heap_frame
  | exact GzReadFrameHU.gz_rhinvC_frame | exact GzCallConcU.gzc_prelro_frameU
  | exact GzRpresLawsU.gz_tls_belowU | exact GzCallConcU.gzc_rpres_transU
  | exact GzCallConcU.gzc_rpres_listU | exact GzCallConcU.gzc_rpres_clientU
  | exact GzCallConcU.gzc_rclient_aboveU | exact GzCallConcU.gzc_rclient_monoU
  | exact GzCallConcU.gzc_prelro_rpresU | exact GzCallConcU.gzc_tls_clientU
  | exact GzRpresLawsU.gz_rheap_tls_U | exact GzCallConcU.gzc_rpres_blkU
  | exact GzCallConcU.gzc_heap_apart_xsysU | exact GzBmapLawsInstP.bmap_lookup_inst
  | exact GzBmapLawsInstP.rheap_nodup_U | exact GzCallConcU.gzc_bmap_keepU
  | solve [intros; exact I] | solve [split; apply Z.leb_le; vm_compute; reflexivity]
  | exact (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e SnprintfDynSUL_proof.snprintf_dyn_proofSUL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e
      (fun _ _ => True) GzWriteDSU.GZERROR_DEPTH_U ltac:(apply Z.leb_le; vm_compute; reflexivity)) ].
Qed.

Definition arm_44_U write := ClosedArmsU40.arm_44_U (gzwrite_U write).
End Write.
