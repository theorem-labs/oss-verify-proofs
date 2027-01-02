(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads Common/PlacementSearch.v in place of
   PlacementSearch.v, which is deleted; the two texts differ only in the deleted file's `Unset Lia Cache. Unset Nia
   Cache. Unset Nra Cache.` line; its copy of the code of Common/PropExec.v is replaced by a Require Export of
   Common/PropExec.v; its header lines (the BvWf hint and the lia and nia redefinitions) stay; the body of its lia
   tactic is a named tactic that other files call; its Hint Extern on BvWf is #[local]. *)
(* Modified by Theorem Labs, 2026-12: its redefinitions of lia and nia made Local; a name for the body it gives nia. *)
(* Modified by Theorem Labs, 2026-12: comments that gave a merged file's path give its new place; 1 comment is reworded;
   1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PropExec.v, SHA-256
   763bf200512e56b7a6c19c92adfde23cdd83dd859152548551810f2b4576332a; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PropExec.v, SHA-256
   68d77400d9a8d94efbf10f05cd5193d1cc1d07243b93c9b64d92858021c79139; with the module paths of this target. *)
(** * PropExec — Common/PropExec.v, with the BvWf hint, lia and nia

    This file re-exports Common/PropExec.v, the propositional single-step engine ([mkst]/[getr]/[regupd], value shapes
    [v_addi]/[v_mul]/[v_andi], conditions [c_lts]/[c_eq], per-instruction [step_*] lemmas) with the layout and read
    lemmas that a symbolic read of argv bytes needs.

    What the file itself holds is the tactic [solve_BvWf_fast] (here a local hint for [BvWf] goals), [lia_noncert], a
    lia that first tries a goal without variables without its hypotheses, and [nia_of_propexec], the same for nia. Other
    files name the three; the redefinitions of lia and nia below are local to this file. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  PlacementSearch.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Import ListNotations.
Open Scope bv_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac bvwf_has_var t := match t with context [?x] => is_var x end.
Ltac solve_BvWf_fast :=
  lazymatch goal with
  | |- BvWf ?n ?v =>
      tryif bvwf_has_var v then fail else
      tryif bvwf_has_var n then fail else
      tryif has_evar v then fail else
      tryif has_evar n then fail else
      (vm_compute; exact I)
  end.
#[local] Hint Extern 9 (BvWf _ _) => solve_BvWf_fast : typeclass_instances.

Ltac noncert_clear_all := repeat match goal with H : _ |- _ => clear H end.
Ltac noncert_goal_has_var :=
  match goal with |- ?G => match G with context [?x] => is_var x end end.
Ltac lia_noncert :=
  tryif noncert_goal_has_var then (Zify.zify; xlia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xlia zchecker]
             | Zify.zify; xlia zchecker ].
Local Ltac lia ::= lia_noncert.
Ltac nia_of_propexec :=
  tryif noncert_goal_has_var then (Zify.zify; xnia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xnia zchecker]
             | Zify.zify; xnia zchecker ].
Local Ltac nia ::= nia_of_propexec.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Export
  PropExec.
