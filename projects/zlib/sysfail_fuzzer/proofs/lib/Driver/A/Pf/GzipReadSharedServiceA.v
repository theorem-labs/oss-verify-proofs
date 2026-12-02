(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofModel GzipReadStaticCallA
  GzipReadCasesA GzipReadAtFileLoopA GzipReadAtCopyA GzipReadCopyCasesA
  GzipGetcEofStackA GzipGetcInvokeA GzipGetcRegistrationA GzipReadPendingSkipContractsA
  GzipReadPendingSkipCasesA GzipReadPendingReportA GzipReadPendingExactA.
Local Open Scope Z_scope.
Local Notation io := AddrAS.d_sc_io.

Definition static_needed g n b :=
  b=io /\ GzipReadCasesA.remaining g n /\ ~GzipReadAtFileLoopA.empty_copy g /\ ~GzipReadCopyCasesA.buffered g n.
Definition stack_needed g n b :=
  n=1 /\ GzipGetcRegistrationA.request g /\ ~GzipReadAtEofModel.ordinary_eof g /\ exists fb, 0<fb /\ fb mod 64=0 /\ b=fb+32.
Definition needed g n b := static_needed g n b \/ stack_needed g n b.

Section Read.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z).
Definition service_on (request:gzst->Z->Z->Prop) := forall g n p b, gz_mode g=GZ_READ -> 0<n<=32768 ->
  request g n b -> GzipGetcEofStackA.read_at resv D g n p b.
Definition service := service_on needed.

Lemma static (read:service) g n : 33248<=D -> gz_mode g=GZ_READ -> 0<=n<=32768 ->
  (GzipReadAtFileLoopA.empty_copy g -> GzReadM.gz_serious g=false) ->
  GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth mode width status.
  apply (GzipReadCasesA.reduce_to resv D g n _ (GzipReadStaticCallA.add_runtime resv _ D g n));[lia|exact width|].
  intro remaining. pose proof (proj1 remaining) as positive.
  destruct (GzipReadAtFileLoopA.empty_copy_dec g) as [copy|other].
  - apply GzipReadAtCopyA.at_handle;[exact depth|lia|exact copy|now apply status].
  - refine (GzipReadCopyCasesA.cover resv D g n depth (proj2 width) _ remaining other).
    intros residual outside unbuffered p.
    exact (read g n p io mode ltac:(lia) (or_introl (conj eq_refl (conj residual (conj outside unbuffered))))).
Qed.

Lemma stack (read:service) (depth:272<=D) :
  GzipGetcInvokeA.service resv D (fun g=>GzipGetcInvokeA.conditions g /\ GzipGetcRegistrationA.request g).
Proof.
  apply GzipGetcEofStackA.from_stack. intros g p fb mode request live aligned.
  destruct (GzipReadAtEofModel.ordinary_eof_dec g) as [terminal|pending].
  - apply GzipGetcEofStackA.ordinary_at;[exact depth|lia|exact terminal].
  - apply (read g 1 p (fb+32) mode ltac:(lia)). right. split;[reflexivity|]. split;[exact request|]. split;[exact pending|]. exists fb;tauto.
Qed.



Lemma from_pending (depth:33248<=D)
    (report:forall n f,0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat -> GzipReadPendingReportA.nonempty resv D n f f) :
  service_on (fun g n b=>(static_needed g n b /\ ~GzipReadPendingSkipContractsA.pending g) \/ stack_needed g n b) ->
  service.
Proof.
  intros other g n p b mode width [[-> [remaining [occupied unbuffered]]]|stack].
  - refine (GzipReadPendingSkipCasesA.cover resv D g n depth (proj2 width) _ _ remaining occupied unbuffered p).
    + intros positive. exact (GzipReadPendingSkipCasesA.from_nonempty_report resv D depth report n width).
    + intros not_pending rest nonempty outside ptr. apply (other g n ptr io mode width). left.
      exact (conj (conj eq_refl (conj rest (conj nonempty outside))) not_pending).
  - apply (other g n p b mode width);now right.
Qed.
Lemma from_exact_seek (depth:33248<=D)
    (report:forall n f,0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat -> GzipReadPendingReportA.exact_direct resv D n f f) :
  service_on (fun g n b=>(static_needed g n b /\ ~GzipReadPendingSkipContractsA.pending g) \/ stack_needed g n b) ->
  service.
Proof.
  apply from_pending;[exact depth|]. intros n f width fuel.
  destruct (GzipReadAtFileLoopA.fuel_room f n ltac:(lia) fuel) as [fits _].
  apply GzipReadPendingReportA.from_exact;first [exact depth|exact width|lia|apply report;assumption].
Qed.

Theorem pending_complete (depth:33248<=D) :
  service_on (fun g n b=>(static_needed g n b /\ ~GzipReadPendingSkipContractsA.pending g) \/ stack_needed g n b) ->
  service.
Proof.
  apply from_pending;[exact depth|]. intros n f width fuel.
  destruct (GzipReadAtFileLoopA.fuel_room f n ltac:(lia) fuel) as [fits extra].
  apply GzipReadPendingExactA.nonempty;[exact depth|exact width|lia|lia].
Qed.
End Read.
