(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.EnoughBound_286_9_14 — the enough.c cell of EnoughBound_286_9_14.v under this folder's name.

    The statement speaks of EnoughDP only, which both folders load, so the plain cell is the proof. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.EnoughBound_286_9_14.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma eb_286_9_14 : enough_bound 286 9 14 = Some 822.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.EnoughBound_286_9_14.eb_286_9_14. Qed.
