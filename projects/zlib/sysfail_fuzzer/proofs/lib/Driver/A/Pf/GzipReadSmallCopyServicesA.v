(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSmallCopyCasesA GzipReadSmallCopyOrdinaryA
  GzipReadSmallCopyReturnA GzipReadSmallCopyStepA GzipReadFileLoopCasesA.
Local Open Scope Z_scope.
Module Cases := GzipReadSmallCopyCasesA.
Module Step := GzipReadSmallCopyStepA.

Definition reported {rc:runConstT} resv D n : Prop :=
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11,
    Step.reported resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

Lemma services {rc:runConstT} resv D n : 4624<=D -> n<=32768 -> reported resv D n -> Cases.services resv D n.
Proof.
  intros depth width report L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11. split.
  - apply GzipReadSmallCopyOrdinaryA.from_fetch;[exact depth|exact width|apply GzipReadSmallCopyReturnA.copied;lia].
  - apply report.
Qed.

Lemma cover {rc:runConstT} resv D n g : 4624<=D -> n<=32768 ->
  (0<n -> reported resv D n) -> Cases.outside resv D g n -> GzipReadFileLoopCasesA.needed_copy resv D g n.
Proof.
  intros depth width report other remaining. apply (Cases.cover resv D g n width);[|exact other|exact remaining].
  apply services;[exact depth|exact width|apply report;exact (proj1 remaining)].
Qed.
