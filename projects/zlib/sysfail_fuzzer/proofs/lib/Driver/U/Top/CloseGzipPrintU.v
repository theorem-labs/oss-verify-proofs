(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Spec LinkUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Site Spec Ubsan.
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


Lemma vacate_link : GzipVacate.Spec.contract LinkUbsan.image.
Proof.
  apply LinkUbsan.lift.
  eapply GzVacatePfU.gz_vacate_proofU with (rclientS := GzCallConcU.gzc_rclientU); gzip_law.
Qed.

Definition gzip_vacate := LinkUbsan.lower vacate_link.

Lemma gzvprintf_instU F LA : GzipPrint.Spec.contract (GzipPrint.Ubsan.image F LA Site.packed).
Proof.
  apply GzipPrint.Ubsan.lift.
  eapply GzVprintfPfU.gzvprintf_okU; first [gzip_law | exact GzVprintfVsnU.gzv_vsn9U | exact gzip_vacate
    | exact (ClosedArmsU40Read.error_U (GzCallConcU.gzc_str_outU F LA))
    | solve [eapply AsmGzCloseU.d6_init; apply Z.leb_le; vm_compute; reflexivity]].
Qed.

Lemma print_U : @AsmArmsU_48.P_48_GZPRINTF rc.
Proof.
  intros F LA. eapply GzPrintfProofU.gzprintf_proofS; try gzip_law.
  exact (GzipPrint.Ubsan.lower F LA Site.packed (gzvprintf_instU F LA)).
Qed.
Definition print_link F LA := GzipPrint.Ubsan.lift F LA Site.variadic (print_U F LA).
Definition arm_48_U := ClosedArmsU40.arm_48_U
  (fun F LA => GzipPrint.Ubsan.lower F LA Site.variadic (print_link F LA)).
End Print.
