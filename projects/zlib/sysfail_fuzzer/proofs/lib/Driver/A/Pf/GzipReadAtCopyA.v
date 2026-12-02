(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileLoopA GzipReadStaticCallA GzipReadSmallCopyCasesA
  GzipReadSmallCopyServicesA GzipFetchFileReportA.
Local Open Scope Z_scope.
Module File := GzipReadAtFileLoopA.
Module Service := GzipReadSmallCopyServicesA.

Lemma reported {rc:runConstT} resv D n : 33248<=D -> 0<n<=32768 -> Service.reported resv D n.
Proof.
  intros depth width L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  apply GzipFetchFileReportA.reported;lia.
Qed.

Theorem at_handle {rc:runConstT} resv D g n : 33248<=D -> 0<n<=32768 -> File.empty_copy g ->
  GzReadM.gz_serious g=false -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth width copy status. apply File.copy_at_handle;[lia|exact width|exact copy|].
  intros d. apply GzipReadSmallCopyCasesA.available;[exact width|exact status|].
  apply Service.services;[lia|lia|exact (reported resv D n depth width)].
Qed.
