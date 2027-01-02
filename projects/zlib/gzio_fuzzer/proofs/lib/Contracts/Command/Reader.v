(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Import Spatial Resource.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Import Spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Checksum Require Event.
Import ListNotations.
Local Open Scope Z_scope.

Lemma direct_split rom : split_access (direct rom).
Proof. intros. split; exact I. Qed.

Lemma checked_split rom base : split_access (Event.shadow rom base).
Proof.
  intros m p b rest H.
  change (Event.observed rom base m p (Z.of_nat (S (length rest)))) in H.
  split.
  - intros i R. apply H. change (0 <= i < 1) in R. lia.
  - intros i R. specialize (H (1 + i) ltac:(lia)).
    replace (p + 1 + i) with (p + (1 + i)) by lia. exact H.
Qed.

Section Selection.
Context {run : Z -> Prop} (calls : table run).
Variables (rom m : heap) (p b : Z) (rest : list Z).
Hypothesis bytes : Event.raw rom m p (map (Z_to_bv 8) (b :: rest)).
Hypothesis chars : Forall (fun c => 0 <= c < 256) (b :: rest).

Theorem plain : run (b mod 26) /\ 0 <= b < 256 /\ Event.raw rom m p [Z_to_bv 8 b].
Proof.
  destruct (dispatch _ (direct_split rom) calls p b rest m (conj (conj bytes chars) I))
    as [Selected [[[Read Range] _] _]].
  exact (conj Selected (conj (Forall_inv Range) Read)).
Qed.

Theorem checked base :
  (0 < Z.of_nat (length (b :: rest)) ->
    Event.observed rom base m p (Z.of_nat (length (b :: rest)))) ->
  run (b mod 26) /\ 0 <= b < 256 /\ Event.raw rom m p [Z_to_bv 8 b] /\
  exists sh, Event.raw rom m (Event.index base p) [sh] /\ Event.check_byte sh p.
Proof.
  intro H.
  destruct (dispatch _ (checked_split rom base) calls p b rest m
    (conj (conj bytes chars) (H ltac:(cbn; lia)))) as [Selected [[[Read Range] Watch] _]].
  change (Event.observed rom base m p 1) in Watch.
  specialize (Watch 0 ltac:(lia)). rewrite Z.add_0_r in Watch.
  exact (conj Selected (conj (Forall_inv Range) (conj Read Watch))).
Qed.
End Selection.
