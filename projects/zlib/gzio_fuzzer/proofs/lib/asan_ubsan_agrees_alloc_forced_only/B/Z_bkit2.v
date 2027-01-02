(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_ukit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 13 of its 27 lines of code are new or changed and 158 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_bkit2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac gdecide_true :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    try guard_al c; try guard_notb c; try (rewrite xor_guard by lia); try (rewrite xor_guard1 by lia); try (rewrite xor_guard_sub by lia);
    try (rewrite xor_guard_idx by lia); try (rewrite slti0_false by lia); try (rewrite !slt_lxor by lia); try guard_b2z;
    lazymatch goal with |- evt _ _ (MS _ _ (if ?c' then _ else _) _ _ _ _) =>
      first [ br_true
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply ltu_neg_false; lia]
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply eqb_neg_false; lia]
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply eqb_neg_false'; lia] ] end
  end.

Ltac gTi := zs2; gdecide_true.

Ltac bstepi T :=
  ustep T;
  try (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | gdecide_true ] end).
Ltac bwalki X T := let x := eval cbv in X in
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail | _ => bstepi T end).
