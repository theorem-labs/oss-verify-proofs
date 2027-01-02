(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.EnoughRun_286_9_15 — the enough.c cell of EnoughRun_286_9_15.v under this folder's name.

    The statement speaks of EnoughDP only, which both folders load, so the plain cell is the proof. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.EnoughRun_286_9_15.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_15 : enough_run 286 9 15 = Some (18418653064601104, Some 852).
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.EnoughRun_286_9_15.c_286_9_15. Qed.
