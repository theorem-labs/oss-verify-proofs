(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* Each cell is checked by ONE kernel evaluation (`native_cast_no_check` /
   `vm_cast_no_check` of `eq_refl` at the cell's own RHS) rather than `native_compute. reflexivity.`, which would evaluate the goal
   twice (tactic + the kernel's cast re-check); the native evaluator keeps its oracle role (the kernel's
   native cast check IS the native evaluation). *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Export
  EnoughRun_30_6_8 EnoughRun_30_6_15 EnoughRun_286_9_12 EnoughRun_286_9_15.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(* PA probes: expect "Closed under the global context" on all three. *)
Print Assumptions c_286_9_15.
Print Assumptions c_30_6_15.
Print Assumptions enough_run.
