(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughBound_286_9_13 — the enough.c cell (286, 9, 13), for EnoughFitsB10.v.

    enough_run = EnoughFast's closed form of it, evaluated once by the kernel. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP Core.EnoughFast.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_286_9_13 : enough_bound 286 9 13 = Some 806.
Proof.
  unfold enough_bound. rewrite (enough_run_fast 286 9 13 13 9) by reflexivity.
  vm_cast_no_check (eq_refl (Some 806)).
Qed.
