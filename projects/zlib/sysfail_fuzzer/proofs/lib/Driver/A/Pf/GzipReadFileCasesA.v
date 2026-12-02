(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileA GzipReadCasesA GzipReadFileRequestA GzipReadStaticCallA.
Local Open Scope Z_scope.
Module File := GzipReadAtFileA.
Module Request := GzipReadFileRequestA.

Definition needed {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  Request.on resv D g n (fun d=>File.direct g n -> Request.last_read g n d<0).

Lemma direct_cases g n : File.direct g n \/ ~File.direct g n.
Proof.
  unfold File.direct. destruct (Z.eq_dec (gz_skip g) 0),(Z.eq_dec (gz_have g) 0),
    (Z.eq_dec (gz_again g) 0),(Z.eq_dec (gz_eof g) 0),(Z.eq_dec (gz_how g) COPY),
    (Z_le_dec (2*gz_size g) n);tauto.
Qed.

Definition needed_pinned {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  Request.on_pinned resv D g n (fun d=>File.direct g n -> Request.last_read g n d<0).

Local Lemma reduce_files {rc:runConstT} resv D g n (goal:Prop) (on:(_->Prop)->Prop) :
  (GzipReadStaticCallA.at_handle resv D g n -> goal) ->
  (forall P, (forall d,P d \/ ~P d) -> on P -> on (fun d=>~P d) -> goal) ->
  (forall P, (forall d,P d) -> on P -> goal) ->
  (forall P Q, (forall d,Q d -> P d) -> on P -> on Q) ->
  (Request.on resv D g n (fun d=>0<=Request.last_read g n d) -> on (fun d=>0<=Request.last_read g n d)) ->
  4416<=D -> 0<=n<=32768 ->
  (GzipReadCasesA.remaining g n -> on (fun d=>File.direct g n -> Request.last_read g n d<0)) -> goal.
Proof.
  intros known join total restrict native depth width rest.
  apply (GzipReadCasesA.reduce_to resv D g n goal known);[lia|exact width|]. intros left_over.
  specialize (rest left_over). pose proof (proj1 left_over) as positive.
  destruct (direct_cases g n) as [copy|outside].
  - eapply (join (fun d=>0<=Request.last_read g n d)).
    + intros d;destruct (Z_le_dec 0 (Request.last_read g n d));tauto.
    + apply native,File.nonnegative;first [assumption|lia].
    + eapply restrict;[|exact rest]. intros d failed _;lia.
  - eapply total;[|exact rest]. intros d copy;contradiction.
Qed.

Theorem reduce {rc:runConstT} resv D g n : 4416<=D -> 0<=n<=32768 ->
  needed resv D g n -> GzipReadStaticCallA.at_handle resv D g n.
Proof.
  exact (reduce_files resv D g n _ (Request.on resv D g n) (fun ready=>ready)
    (Request.join resv D g n) (Request.total resv D g n) (Request.restrict resv D g n) (fun ready=>ready)).
Qed.

Theorem reduce_pinned {rc:runConstT} resv D g n : 4416<=D -> 0<=n<=32768 ->
  needed_pinned resv D g n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  exact (reduce_files resv D g n _ (Request.on_pinned resv D g n) (GzipReadStaticCallA.add_runtime resv _ D g n)
    (Request.join_pinned resv D g n) (Request.total_pinned resv D g n) (Request.restrict_pinned resv D g n)
    (Request.add_pin resv D g n _)).
Qed.
