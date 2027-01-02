(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzStackA GzCalleeTabA GzStkbA.
Local Open Scope Z_scope.

Lemma gA_stki : 256 + RT_STACK <= xsA XAInflateInit2_ /\ 112 + cstackA CMalloc <= xsA XAInflateInit2_.
Proof. unfold xsA. cbn [cstackA]. unfold ZA_STACK, RT_STACK. lia. Qed.
