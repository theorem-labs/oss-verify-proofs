(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * WalkMem: [WalkStore], with the store and call tactics of [Lib/StoreFast.v] in force.

    A file that imports this one gets the forms of [WalkStore], and in place of the tactics of [Lib/Step.v] and
    [Lib/Tac.v] that carry the facts about memory over a store or a call it gets those of [Lib/StoreFast.v], which
    prove each fact about sizes and distances once.  A file that only loads it keeps its own. *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.Step
  asan_ubsan_agrees_alloc_forced_only.Lib.Tac asan_ubsan_agrees_alloc_forced_only.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Export asan_ubsan_agrees_alloc_forced_only.Lib.WalkStore.

#[export] Ltac simpl_sizes ::= simpl_sizes_goal.
#[export] Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
#[export] Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
#[export] Ltac mem_after_store ::= mem_after_store_fast.
#[export] Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
