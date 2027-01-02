(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Handle Granular Resource.
Import ListNotations.
Local Open Scope Z_scope.

Definition buffer segs (watch : Z -> Z -> assertion) p n (bytes : list byte) :=
  Resource.Build_resource (Handle.fields segs p [CB n bytes]) (watch p (Z.of_nat n)).

Definition checked segs := buffer segs (Granular.block segs True).

Lemma pack segs m p n bytes :
  rw_cells segs m p [CB n bytes] -> shz segs m p (Z.of_nat n) ->
  holds (Resource.footprint (checked segs p n bytes)) m.
Proof. intros H S. split; [exact H|intros _; exact (conj S I)]. Qed.

Lemma unpack segs m p n bytes :
  0 < Z.of_nat n -> holds (Resource.footprint (checked segs p n bytes)) m ->
  rw_cells segs m p [CB n bytes] /\ shz segs m p (Z.of_nat n).
Proof. intros N [H S]. exact (conj H (proj1 (S N))). Qed.

Definition received segs watch p n old start bytes :=
  Resource.footprint (buffer segs watch p n (replace_bytes old (Z.to_nat start) bytes)).

Lemma extend segs m p old start prior bytes :
  0 <= start -> start + Z.of_nat (length prior) <= Z.of_nat (length old) ->
  0 < Z.of_nat (length old) ->
  holds (received segs (Granular.block segs True) p (length old)
    (replace_bytes old (Z.to_nat start) prior) (start + Z.of_nat (length prior)) bytes) m ->
  rw_cells segs m p [CB (length old) (replace_bytes old (Z.to_nat start) (prior ++ bytes))] /\
  shz segs m p (Z.of_nat (length old)).
Proof.
  intros A B C. unfold received.
  replace (Z.to_nat (start + Z.of_nat (length prior))) with (Z.to_nat start + length prior)%nat by lia.
  rewrite GzipAvailBytes.append by lia. apply unpack. exact C.
Qed.
