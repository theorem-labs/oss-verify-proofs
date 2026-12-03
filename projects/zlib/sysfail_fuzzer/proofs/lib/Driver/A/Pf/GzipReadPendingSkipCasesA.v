(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtPendingFileA GzipReadPendingSkipContractsA
  GzipReadCopyCasesA GzipReadSmallCopyServicesA GzipReadAtCopyA GzipReadAtFileLoopA
  GzipReadPendingGuardA GzipReadPendingReportA GzipReadPendingSkipSeriousA.
Local Open Scope Z_scope.

Definition outside {rc:runConstT} resv D g n :=
  ~GzipReadPendingSkipContractsA.pending g -> GzipReadCopyCasesA.outside resv D g n.

Lemma cover {rc:runConstT} resv D g n : 33248<=D -> n<=32768 ->
  (0<n -> GzipReadAtPendingFileA.services resv D n) -> outside resv D g n -> GzipReadCopyCasesA.outside resv D g n.
Proof.
  intros depth limit leaves other. unfold outside in other.
  destruct (Z.eq_dec (gz_mode g) GZ_READ),(Z.eq_dec (gz_how g) COPY),(Z_lt_dec 0 (gz_size g)),(Z_lt_dec 0 (gz_skip g));
    try (refine (other _);unfold GzipReadPendingSkipContractsA.pending;intuition lia).
  intros remaining occupied buffered. pose proof (proj1 remaining) as positive.
  apply GzipReadAtPendingFileA.at_handle_pinned;[exact depth|lia|unfold GzipReadPendingSkipContractsA.pending;tauto| |apply leaves;lia].
  apply GzipReadSmallCopyServicesA.services;[lia|lia|apply GzipReadAtCopyA.reported;lia].
Qed.

 
Lemma from_nonempty_report {rc:runConstT} resv D : 33248<=D ->
  (forall n f, 0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat -> GzipReadPendingReportA.nonempty resv D n f f) ->
  forall n,0<n<=32768 -> GzipReadAtPendingFileA.services resv D n.
Proof.
  intros depth reports n width f fuel.
  destruct (GzipReadAtFileLoopA.fuel_room f n ltac:(lia) fuel) as (fit & room).
  rewrite Nat2Z.inj_sub,Z2Nat.id in room by lia. split;[apply GzipReadPendingGuardA.run;lia|].
  split;[apply GzipReadPendingReportA.reduce;[lia|lia|lia|apply reports;assumption]|].
  apply GzipReadPendingSkipSeriousA.read_serious;lia.
Qed.
