(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverRemaining.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSiteA GzipReadBufferedSiteA GzipFreadDriverA GzipFreadOperationA GzipFreadRequestsA GzipFreadBufferedSiteA
  GzipGetcRegistrationA GzipGetcInvokeA
  GzipUngetcInitializedA GzipGetsCasesA GzipReadOperationA DirectOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA DriverStackOperationA DriverRegistryA PinnedGzipCloseA.
Import ListNotations.
Local Notation serviced := [39;40;41;42;43;55]%N.

Definition other_opcodes : list N :=
  filter (fun k=>if in_dec N.eq_dec k serviced then false else true) DriverRemaining.asan_opcodes.

Section Registry.
  Context {rc:runConstT} (resv:list (Z*Z))
    (compress:PinnedGzipCloseA.compress resv) (initialize:PinnedGzipCloseA.initialize resv).
  Local Notation op := (DriverStackOperationA.at_dispatch resv).
  Local Notation depth := (DriverCloseDepthA.depth-112)%Z.

  Theorem missing_with_gets (scoped:N->Prop) (accept:forall k,op k -> scoped k)
      (read:scoped 39%N) (fread:scoped 40%N) (getc:scoped 41%N)
      (ungetc:scoped 42%N)
      (gets:scoped 43%N)
      (direct:op 55%N) k :
    In k DriverRemaining.asan_opcodes -> (In k other_opcodes -> op k) -> scoped k.
  Proof.
    intros unregistered other.
    destruct (N.eq_dec k 39) as [->|other39].
    { exact read. }
    destruct (N.eq_dec k 40) as [->|other40].
    { exact fread. }
    destruct (N.eq_dec k 41) as [->|other41].
    { exact getc. }
    destruct (N.eq_dec k 42) as [->|other42].
    { exact ungetc. }
    destruct (N.eq_dec k 43) as [->|other43].
    { exact gets. }
    destruct (N.eq_dec k 55) as [->|other55].
    { apply accept;exact direct. }
    apply accept,other,filter_In. split;[exact unregistered|].
    destruct (in_dec N.eq_dec k serviced) as [found|];[cbn [In] in found;intuition congruence|reflexivity].
  Qed.
  Definition missing_scoped scoped accept read fread getc ungetc
      (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d) :=
    missing_with_gets scoped accept read fread getc ungetc
      (accept 43%N (DriverStackOperationA.at_dispatch_of resv 43%N (GzipGetsCasesA.remaining_loop resv gets))).
  Theorem missing_row (scoped:N->Prop) (accept:forall k,op k -> scoped k)
      (read:scoped 39%N) (fread:scoped 40%N) (getc:scoped 41%N)
      (ungetc:GzipUngetcSiteA.call resv GzipUngetcInitializedA.pending)
      (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d)
      (direct:op 55%N) k :
    In k DriverRemaining.asan_opcodes -> (In k other_opcodes -> op k) -> scoped k.
  Proof.
    apply missing_scoped;try assumption.
    apply accept,DriverStackOperationA.at_dispatch_of. exact (GzipUngetcInitializedA.remaining_read resv ungetc).
  Qed.
  Definition missing_rows scoped accept read fread getc ungetc gets direct
      (other:forall k,In k other_opcodes -> op k) :=
    fun k missing => missing_row scoped accept read fread getc ungetc gets direct k missing (other k).
  Theorem remaining_rows (read:op 39%N) (fread:op 40%N) (getc:op 41%N)
      (ungetc:GzipUngetcSiteA.call resv GzipUngetcInitializedA.pending)
      (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d)
      (direct:op 55%N)
      (other:forall k,In k other_opcodes -> op k) :
    DriverRegistryA.remaining resv compress initialize.
  Proof.
    apply DriverRemaining.asan_remaining;[reflexivity|].
    exact (missing_rows op (fun _ arm=>arm) read fread getc ungetc gets direct other).
  Qed.
  Theorem remaining
      (read:GzipReadSiteA.call resv (fun n g=>gz_mode g=GZ_READ /\ ~GzipReadBufferedSiteA.available n g))
      (fread:GzipFreadDriverA.callee_when resv (fun F d m g size items=>GzipFreadOperationA.read_runtime resv F d m g /\
        GzipFreadRequestsA.active g size items /\ ~GzipFreadBufferedSiteA.available g size items))
      (getc:GzipGetcInvokeA.service resv depth GzipGetcRegistrationA.request)
      (ungetc:GzipUngetcSiteA.call resv GzipUngetcInitializedA.pending)
      (gets:forall d,GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d)
      (direct:forall d,DirectOperationA.needs_look d=true -> DirectOperationA.on_input resv d)
      (other:forall k,In k other_opcodes -> op k) :
    DriverRegistryA.remaining resv compress initialize.
  Proof.
    apply remaining_rows;try assumption.
    - apply DriverStackOperationA.at_dispatch_of. exact (GzipReadBufferedSiteA.remaining resv read).
    - apply DriverStackOperationA.at_dispatch_of. exact (GzipFreadBufferedSiteA.remaining_read resv fread).
    - apply (GzipGetcRegistrationA.getc resv depth getc). unfold DriverCloseDepthA.depth,GzStackDepthsSA.GZERROR_STACK_SA;lia.
    - apply DriverStackOperationA.at_dispatch_of. exact (DirectOperationA.remaining resv direct).
  Qed.
End Registry.
