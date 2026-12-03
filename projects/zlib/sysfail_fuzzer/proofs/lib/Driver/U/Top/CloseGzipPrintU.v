(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzVacateSU GzRepsC GzWriteDSU
  GzRpresFreshU GzCstoreU GzRheapApartU GzRheapWordU GzReadFrameHU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU GzMsgRoKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSspLawU GzPrintfProofU GzVprintfPfU GzVacatePfU GzVprintfVsnU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_48 ClosedArmsU40 ClosedArmsU40Read ClosedArmsU238 AsmGzCloseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import GzipLawsU.
Open Scope Z_scope.

Section Print.
Context {rc : runConstT}.


Lemma gzip_vacate : @GzVacateSU.gz_vacate_stmtU rc
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
    GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
    GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
Proof.
  eapply GzVacatePfU.gz_vacate_proofU with (rclientS := GzCallConcU.gzc_rclientU); gzip_law.
Qed.

Lemma print_U : @AsmArmsU_48.P_48_GZPRINTF rc.
Proof.
  intros F LA. eapply GzPrintfProofU.gzprintf_proofS; try gzip_law.
  eapply GzVprintfPfU.gzvprintf_okU; first [gzip_law | exact GzVprintfVsnU.gzv_vsn9U | exact gzip_vacate
    | exact (ClosedArmsU40Read.error_U (GzCallConcU.gzc_str_outU F LA))
    | solve [eapply AsmGzCloseU.d6_init; apply Z.leb_le; vm_compute; reflexivity]].
Qed.
Definition arm_48_U := ClosedArmsU40.arm_48_U print_U.
End Print.
