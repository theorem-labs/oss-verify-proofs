(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtCopyA GzipReadAtBufferedFileA GzipReadAtSkippedFileA GzipReadAtFileLoopA
  GzipReadSmallCopyCasesA GzipReadSmallCopyServicesA GzipReadCasesA GzipReadStaticCallA GzipReadPendingEndA.
Local Open Scope Z_scope.

Definition buffered g n := GzipReadAtBufferedFileA.partial g n \/ GzipReadAtSkippedFileA.refills g n \/ GzipReadPendingEndA.beyond g.

Definition outside {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  ~GzipReadAtFileLoopA.empty_copy g -> ~buffered g n -> GzipReadStaticCallA.at_handle_pinned resv D g n.

Lemma at_handle {rc:runConstT} resv D g n : 33248<=D -> 0<n<=32768 -> buffered g n ->
  GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth width input.
  assert (service:GzipReadSmallCopyCasesA.services resv D n)
    by (apply GzipReadSmallCopyServicesA.services;[lia|lia|exact (GzipReadAtCopyA.reported resv D n depth width)]).
  destruct input as [prefix|[skipped|ending]].
  - apply GzipReadAtBufferedFileA.at_handle_pinned;[lia|lia|exact prefix|exact service].
  - apply GzipReadAtSkippedFileA.at_handle_pinned;[lia|lia|exact skipped|exact service].
  - apply GzipReadPendingEndA.at_handle_pinned;first [eassumption|lia].
Qed.

Lemma cover {rc:runConstT} resv D g n : 33248<=D -> n<=32768 -> outside resv D g n ->
  GzipReadSmallCopyCasesA.outside resv D g n.
Proof.
  intros depth width other remaining occupied. pose proof (proj1 remaining) as positive.
  destruct (GzipReadAtBufferedFileA.partial_dec g n) as [prefix|no_prefix].
  - apply at_handle;[exact depth|lia|now left].
  - destruct (GzipReadAtSkippedFileA.refills_dec g n) as [skipped|no_skip].
    + apply at_handle;[exact depth|lia|right;now left].
    + destruct (GzipReadPendingEndA.beyond_dec g) as [ending|more].
      * apply GzipReadPendingEndA.at_handle_pinned;first [eassumption|lia].
      * apply (other remaining occupied);unfold buffered;tauto.
Qed.
