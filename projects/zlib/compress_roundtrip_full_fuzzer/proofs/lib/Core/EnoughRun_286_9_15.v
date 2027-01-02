(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_286_9_15 — the enough.c cell (286, 9, 15).

    enough_run 286 9 15 = EnoughFast's closed form of it (one count phase, then the table search with a memo that
    leaves the memory count out), and the kernel evaluates that once. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP Core.EnoughFast.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_15 : enough_run 286 9 15 = Some (18418653064601104, Some 852).
Proof.
  rewrite (enough_run_fast 286 9 15 15 9) by reflexivity.
  vm_cast_no_check (@eq_refl (option (Z * option Z)) (Some (18418653064601104, Some 852))).
Qed.
