(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of EnoughCheck.v (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * EnoughCheck — LAYER 2: the differential validation harness.
    EVERY Example below was GENERATED FROM THE C ORACLE'S OUTPUT:
    zlib-1.3.1/examples/enough.c (md5                                 ),
    compiled gcc -O2, run per-cell; the C binary is the spec.  The C's own
    overflow asserts passed on every cell (it aborts on big_t overflow),
    so no oracle value is overflow-corrupted.  Grid: 26 success cells
    (incl. ENOUGH_LENS 852 and ENOUGH_DISTS 592 from inftrees.h:49-50),
    one cannot-handle cell (total printed, no table line), two hard
    refusals.  native_compute is the trusted evaluator (oracle role).
        scaffolding (g6-bound lane,           ). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP.
From Stdlib Require Import ZArith.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* FAST TEXT (fasttext-wave2,           ): each cell is now checked by ONE kernel evaluation (`native_cast_no_check` /
   `vm_cast_no_check` of `eq_refl` at the cell's own RHS) instead of `native_compute. reflexivity.`, which evaluated the goal
   twice (tactic + the kernel's cast re-check). Statements untouched; the native evaluator keeps its oracle role (the kernel's
   NATIVEcast check IS the native evaluation). *)

(* SPLIT by                              the cells live one per file. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.EnoughRun_30_6_8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.EnoughRun_30_6_15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.EnoughRun_286_9_12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.UB.EnoughRun_286_9_15.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(* PA         expect "Closed under the global context" on all three. *)
Print Assumptions c_286_9_15.
Print Assumptions c_30_6_15.
Print Assumptions enough_run.
