(* SPDX-License-Identifier: MIT *)
(** * EnoughBound_286_9_14: the cell (286, 9, 14) of the table search of enough.c, evaluated once by the kernel

    [EnoughFast.enough_run_fast] gives the run as one closed term. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP EnoughFast.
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
