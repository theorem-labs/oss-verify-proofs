(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_calloc.v of this fuzz target, with its module paths changed. *)
(* gzio_fuzzer links no calloc (no calloc interceptor, no asan_calloc), so the runtime's
   calloc contract is the trivial one (A/RT_iface.calloc_contract) and this file proves it for RTA.  It replaces
   the source's calloc walk, whose code is not in gzio's image. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_state RT_rep RT_refillstmt.

Theorem rta_calloc : refill_stmt -> calloc_contract RTA.
Proof. intros _. exact I. Qed.
