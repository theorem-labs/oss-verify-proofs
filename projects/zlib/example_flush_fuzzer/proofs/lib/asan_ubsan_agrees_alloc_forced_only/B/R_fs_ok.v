(* reloc-zl14c 027ecacb9923906af8a29cc26f5183a5 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_m2s R_fs_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition FSB_ok2 (FSB : Z) : Prop :=
  (FSB + kFakeStackSize <= 0x7fff7000 \/ kHighShadowEnd < FSB) /\ 0x61c000 <= FSB /\
  FSB + kFakeStackSize <= 2 ^ 47 /\ (FSB mod 4096 = 0).

Lemma fsb_in_mem : forall FSB p, FSB_ok2 FSB -> FSB <= p < FSB + kFakeStackSize -> addr_in_mem p.
Proof. intros FSB p (H1 & H0 & H2 & H3) Hp. unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd, kFakeStackSize in *. lia. Qed.

Definition FSB_okL (FSB : Z) : Prop :=
  FSB + kFakeStackSize <= 0x7fff7000 /\ 0x61c000 <= FSB /\ (FSB mod 4096 = 0).
