(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_286_9_12 — the enough.c oracle cell (286, 9, 12), from EnoughCheck.v.

    enough_run = EnoughFast's closed form of it, evaluated once by the kernel. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP Core.EnoughFast.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Example c_286_9_12 : enough_run 286 9 12 = Some (1910677623397, Some 800).
Proof.
  rewrite (enough_run_fast 286 9 12 12 9) by reflexivity.
  vm_cast_no_check (@eq_refl (option (Z * option Z)) (Some (1910677623397, Some 800))).
Qed.
