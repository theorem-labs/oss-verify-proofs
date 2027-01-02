(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeAlg.v (lines 44-56 and 60-63) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeHaltsA.v (lines 14-32), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67: their trace-set definitions and lemmas, word for word; the other lemmas are new. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/OTraces.v, SHA-256
   b787f2448d29a9e678120f89472aee159d6347d52c735aa2b06e40938b3853ec; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(** * ck/OTraces: trace sets

    A trace set ([TSet]) is a set of finite event traces, the object that [Run.run_scfg] observes ([bh_traces]) and that
    [Equivalence.trace_equiv] compares. [ends_in S T]: every trace of [T] that ends, ends with an exit whose status is
    in [S], and none ends with a kill ([ShapeHaltsA.ends_in], word for word).

    Image-free.  No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
Import ListNotations.

Definition TSet := list event -> Prop.

Definition ends_in (S : list word) (T : TSet) : Prop :=
  (forall tr code fs, T (tr ++ [ExitEv code fs]) -> In code S)
  /\ (forall tr sig fs, ~ T (tr ++ [KillEv sig fs])).

