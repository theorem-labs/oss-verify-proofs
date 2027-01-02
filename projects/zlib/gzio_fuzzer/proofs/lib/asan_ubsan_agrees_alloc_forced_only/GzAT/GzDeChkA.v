(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
Open Scope Z_scope.

Lemma gA_de_chk : forall x, dinvq x -> deflateStateCheck x = false.
Proof.
  intros x ((_ & [_ P] & _) & _). unfold deflateStateCheck.
  destruct P as [E|[E|E]]; rewrite E; reflexivity.
Qed.
