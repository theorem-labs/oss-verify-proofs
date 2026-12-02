(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileReloadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileReloadA GzipReadAtFileErrorA GzipReadFileCasesA
  GzipReadFileSelectedA GzipReadCasesA GzipReadStaticCallA.
Local Open Scope Z_scope.
Module File := GzipReadFileCasesA.File.
Module Request := GzipReadFileCasesA.Request.
Module Selected := GzipReadFileSelectedA.

Definition depth := GzStackDepthsSA.GZERROR_STACK_SA+272.
Definition needed {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  Request.on_pinned resv D g n (fun d=>File.direct g n -> Selected.partial_retry_state g n d).

Lemma cover_reported {rc:runConstT} resv D g n :
  depth<=D -> n<=32768 -> needed resv D g n -> GzipReadFileCasesA.needed_pinned resv D g n.
Proof.
  intros fits upper residual remaining p address count width fuel sfuel enough senough L R d selected.
  specialize (residual remaining p address count width fuel sfuel enough senough L R d).
  destruct (GzipReadFileCasesA.direct_cases g n) as [direct|outside].
  - destruct (Selected.negative_cases g n d (selected direct)) as [reported|partial].
    + pose proof (GzipReadAtFileErrorA.reported resv D g n ltac:(unfold depth,GzStackDepthsSA.GZERROR_STACK_SA in fits;lia)
        ltac:(pose proof (proj1 remaining);lia) direct) as native.
      exact (native p address count width fuel sfuel enough senough L R d reported).
    + exact (residual (fun _=>partial)).
  - apply residual. intro direct;contradiction.
Qed.

Theorem reduce {rc:runConstT} resv D g n : depth<=D -> 0<=n<=32768 ->
  needed resv D g n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros fits width residual. apply GzipReadFileCasesA.reduce_pinned;
    [unfold depth,GzStackDepthsSA.GZERROR_STACK_SA in fits;lia|exact width|apply cover_reported;[assumption|lia|assumption]].
Qed.

Definition needed_after_reload {rc:runConstT} resv D g n := GzipReadCasesA.remaining g n ->
  Request.on_pinned resv D g n (fun d=>File.direct g n ->
    Selected.partial_retry_state g n d /\ ~GzipReadFileReloadModel.selected g n d).

Lemma cover_reload {rc:runConstT} resv D g n :
  4416<=D -> n<=32768 -> needed_after_reload resv D g n -> needed resv D g n.
Proof.
  intros fits upper rest remaining p address count width fuel sfuel enough senough L R d partial.
  specialize (rest remaining p address count width fuel sfuel enough senough L R d).
  destruct (GzipReadFileCasesA.direct_cases g n) as [direct|outside].
  - destruct (GzipReadFileReloadModel.selected_dec g n d) as [reload|other].
    + pose proof (GzipReadAtFileReloadA.reloaded resv D g n fits ltac:(pose proof (proj1 remaining);lia) direct) as native.
      exact (native p address count width fuel sfuel enough senough L R d reload).
    + exact (rest (fun ok=>conj (partial ok) other)).
  - apply rest. intro direct;contradiction.
Qed.
