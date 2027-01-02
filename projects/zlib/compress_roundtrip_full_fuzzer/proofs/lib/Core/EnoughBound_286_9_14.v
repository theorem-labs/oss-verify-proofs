(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughBound_286_9_14 — the enough.c cell (286, 9, 14), for EnoughFitsB10.v.

    enough_run = EnoughFast's closed form of it, evaluated once by the kernel. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP Core.EnoughFast.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_286_9_14 : enough_bound 286 9 14 = Some 822.
Proof.
  unfold enough_bound. rewrite (enough_run_fast 286 9 14 14 9) by reflexivity.
  vm_cast_no_check (eq_refl (Some 822)).
Qed.
