(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzipReadFileLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadPendingSkipContractsA AfterErrorReadCopyContinuationA
  AfterErrorReadFileLoopRunA GzipReadFileHandleA AfterErrorReadAtFileLoopA GzipReadSeriousGuardA AfterErrorReadSmallCopyStepA
  AfterErrorReadSmallCopyRunA AfterErrorReadSmallCopyReturnA AfterErrorReadSmallCopyOrdinaryA AfterErrorFetchFileReportA.
Import ListNotations. Local Open Scope Z_scope.
Module Contract := AfterErrorReadPendingSkipContractsA.
Module Model := GzipReadFileLoopModel.
Module Run := AfterErrorReadFileLoopRunA.
Module Step := AfterErrorReadSmallCopyStepA.
Local Notation count xs := (Z.of_nat (length xs)).

Lemma buffered {rc:runConstT} resv D n g ff extra out :
  33248<=D -> n<=32768 -> GzReadM.gz_serious g=true -> 2*n<=Z.of_nat extra ->
  AfterErrorReadAtFileLoopA.copy_buffered resv D n (S ff) extra g out.
Proof.
  intros deep width status enough. destruct out as [| |fuel len prior h next err];[exact I|exact I|].
  intros same room L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d ms
    _ _ measure amount small header.
  pose proof header as (offset & mode & how & empty & eof & skip & space & frame).
  assert (serious:GzReadM.gz_serious h=true) by (unfold GzReadM.gz_serious in *;now rewrite same).
  destruct (Z.eq_dec (gz_again h) 0) as [idle|retry].
  - eapply GzipReadSeriousGuardA.run with (T:=GzipReadAfterErrorBudgetA.remaining)(g:=h)(prior:=prior);
      first [exact frame|exact mode|exact how|exact empty|exact eof|exact idle|exact serious|lia].
  - eapply (AfterErrorReadSmallCopyRunA.run_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ff Step.eligible);
      [auto|intros x normal;unfold Step.eligible;now rewrite normal|exact width| | | |].
    + apply AfterErrorReadSmallCopyOrdinaryA.from_allowed;[lia|exact width|apply AfterErrorReadSmallCopyReturnA.copied;lia].
    + apply AfterErrorFetchFileReportA.report_allowed;assumption.
    + rewrite Nat2Z.inj_add. lia.
    + unfold Step.ready_for. rewrite <-amount. split;[exact small|]. split;[|exact (conj room header)].
      unfold Step.eligible;rewrite (proj2 (Z.eqb_neq _ _) retry),Bool.andb_false_r;reflexivity.
Qed.

Theorem read_serious {rc:runConstT} resv D n f ff :
  33248<=D -> 0<n<=32768 -> 3*n<=Z.of_nat f -> (0<ff)%nat -> Contract.read_serious resv D n f ff.
Proof.
  intros deep width enough fetch L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g ms mode how size skip empty eof serious margin frame.
  eapply AfterErrorReadCopyContinuationA.from_buffered with (prior:=[])(g:=g)(m:=m)(D:=D);
    first [eassumption|cbn;lia|idtac].
  - unfold Contract.margin,GzipReadFileHandleA.room,GzBoundS.gz_sum in *. cbn. lia.
  - intros out. destruct ff as [|ff];[lia|]. apply buffered;first [assumption|lia].
  - unfold Run.header. cbn [length Z.of_nat]. rewrite Z.sub_0_r.
    split;[lia|]. split;[exact mode|]. split;[exact how|]. split;[exact empty|]. split;[exact eof|]. split;[exact skip|].
    split;[unfold Contract.margin,GzipReadFileHandleA.room,GzBoundS.gz_sum in *;lia|exact frame].
Qed.
