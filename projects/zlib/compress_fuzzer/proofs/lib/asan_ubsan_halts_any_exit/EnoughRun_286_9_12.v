(* SPDX-License-Identifier: MIT *)
(** * EnoughRun_286_9_12: the run of enough.c at the cell (286, 9, 12), evaluated once by the kernel

    [EnoughFast.enough_run_fast] gives the run as one closed term. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP EnoughFast.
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
