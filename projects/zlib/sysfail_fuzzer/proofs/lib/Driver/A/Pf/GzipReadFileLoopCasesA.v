(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRegistrationA GzipReadCasesA GzipReadAtFileA GzipReadAtFileLoopA
  GzipReadFileCasesA GzipReadStaticCallA.
Local Open Scope Z_scope.
Module Loop := GzipReadAtFileLoopA.
Module File := GzipReadAtFileA.

 
Definition needed {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  (File.direct g n -> forall d,Loop.available resv D g n d) /\
  (~File.direct g n -> GzipReadStaticCallA.at_handle_pinned resv D g n).

Lemma cover {rc:runConstT} resv D g n : 33040<=D -> n<=32768 ->
  needed resv D g n -> GzipReadFileCasesA.needed_pinned resv D g n.
Proof.
  intros deep width residual remaining. destruct (residual remaining) as [small other].
  destruct (GzipReadFileCasesA.direct_cases g n) as [direct|outside].
  - pose proof (Loop.at_handle_pinned resv D g n deep ltac:(pose proof (proj1 remaining);lia) direct (small direct)) as native.
    intros p a b extent f sf enough senough L R d selected. exact (native p a b extent f sf enough senough L R d).
  - intros p a b extent f sf enough senough L R d selected. exact (other outside p a b extent f sf enough senough L R d).
Qed.

Theorem reduce {rc:runConstT} resv D g n : 33040<=D -> 0<=n<=32768 ->
  needed resv D g n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof. intros deep width residual;apply GzipReadFileCasesA.reduce_pinned;[lia|exact width|now apply cover]. Qed.


 
Lemma public_status g : ~(GzReadM.gz_serious g=true /\ gz_again g=0 /\ gz_have g=0) ->
  Loop.empty_copy (GzipGetcRegistrationA.read_handle g) ->
  GzReadM.gz_serious (GzipGetcRegistrationA.read_handle g)=false.
Proof.
  intros allowed. unfold GzipGetcRegistrationA.read_handle. destruct (Z.eqb_spec (gz_again g) 0) as [idle|pending].
  - intros (_ & empty & _). destruct (GzReadM.gz_serious g);[exfalso;apply allowed;tauto|reflexivity].
  - intros _. reflexivity.
Qed.

Definition needed_copy {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  (Loop.empty_copy g -> GzReadM.gz_serious g=false -> forall d,Loop.available_copy resv D g n d) /\
  (~Loop.empty_copy g -> GzipReadStaticCallA.at_handle_pinned resv D g n).

Lemma cover_copy {rc:runConstT} resv D g n : 33040<=D -> n<=32768 ->
  (Loop.empty_copy g -> GzReadM.gz_serious g=false) -> needed_copy resv D g n -> GzipReadFileCasesA.needed_pinned resv D g n.
Proof.
  intros deep width status residual remaining. destruct (residual remaining) as [small other].
  assert (native:GzipReadStaticCallA.at_handle_pinned resv D g n).
  { destruct (Loop.empty_copy_dec g) as [copy|outside];[|exact (other outside)].
    exact (Loop.copy_at_handle resv D g n deep ltac:(pose proof (proj1 remaining);lia) copy (small copy (status copy))). }
  intros p a b extent f sf enough senough L R d selected. exact (native p a b extent f sf enough senough L R d).
Qed.
