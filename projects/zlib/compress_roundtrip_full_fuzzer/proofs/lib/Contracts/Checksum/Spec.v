(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.

Record input := { seed : Z; pointer : Z; contents : list Z }.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
Open Scope Z_scope.
Definition span (q : input) : region :=
  fun w => pointer q <= bv_unsigned w < pointer q + Z.of_nat (length (contents q)).
Definition buffer (m : heap) (q : input) := snapshot (span q) m.

Lemma separate_stack q low high :
  (1 <= Z.of_nat (length (contents q)) ->
     pointer q + Z.of_nat (length (contents q)) <= low \/ high <= pointer q) ->
  apart (fun w => low <= bv_unsigned w < high) (span q).
Proof.
  unfold apart, span. intros D x S X.
  destruct (D ltac:(lia)); lia.
Qed.

Inductive width := Narrow | Wide.
Definition decode w (v : Z) :=
  match w with Narrow => v mod 2^32 | Wide => v end.
