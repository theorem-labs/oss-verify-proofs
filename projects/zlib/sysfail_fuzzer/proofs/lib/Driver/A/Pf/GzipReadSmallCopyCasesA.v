(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileLoopA GzipReadFileLoopRunA GzipReadFileLoopCasesA
  GzipReadSmallCopyStepA GzipReadSmallCopyRunA GzipReadStaticCallA GzipReadCasesA.
Local Open Scope Z_scope.
Module File := GzipReadAtFileLoopA.
Module Step := GzipReadSmallCopyStepA.

Definition services {rc:runConstT} resv D n :=
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11,
    Step.ordinary resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
    Step.reported resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

Lemma buffered {rc:runConstT} resv D n g ff extra out : n<=32768 -> GzReadM.gz_serious g=false ->
  2*n<=Z.of_nat extra -> services resv D n -> File.copy_buffered resv D n (S ff) extra g out.
Proof.
  intros width allowed surplus native. destruct out as [| |cut len prior h sy err];[exact I|exact I|].
  intros same margin L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m dx ms
    system errno budget amount small header.
  assert (status:GzReadM.gz_serious h=false) by (unfold GzReadM.gz_serious in *;now rewrite same).
  destruct (native L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) as (ordinary & reported).
  eapply GzipReadSmallCopyRunA.run;[lia|exact ordinary|exact reported| |].
  - rewrite Nat2Z.inj_add. pose proof (proj1 header) as progress. lia.
  - unfold Step.ready,Step.ready_for. rewrite <-amount. exact (conj small (conj status (conj margin header))).
Qed.

Lemma available {rc:runConstT} resv D n g d : 0<n<=32768 -> GzReadM.gz_serious g=false ->
  services resv D n -> File.available_copy resv D g n d.
Proof.
  intros width allowed native wf f out enough scanned.
  destruct f as [|ff];[assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia);lia|].
  apply buffered;[lia|exact allowed|exact (proj2 (File.fuel_room (S ff) n ltac:(lia) enough))|exact native].
Qed.

Definition outside {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  ~File.empty_copy g -> GzipReadStaticCallA.at_handle_pinned resv D g n.

Lemma cover {rc:runConstT} resv D g n : n<=32768 -> services resv D n -> outside resv D g n ->
  GzipReadFileLoopCasesA.needed_copy resv D g n.
Proof.
  intros width native other remaining. split;[|exact (other remaining)].
  intros copy allowed d. apply available;[pose proof (proj1 remaining);lia|exact allowed|exact native].
Qed.
