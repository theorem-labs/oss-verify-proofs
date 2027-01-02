(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2027-01: the lemmas tree_at_must_exit and impl_run_must_exit2, which no proof uses, are
   taken out, and so is what is left of the section HaltsRun. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import PropExec MState Mem Exec ITree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import Exc.

Section Halts.

Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.

Let NSound := node_sound node segs at_node nstep nexit minv nsafe.
Let TreeAt := fun {R} (t : itree node R) Q ms mo => tree_at segs at_node nstep minv nsafe t Q ms mo.

Lemma sstep_exit_event_not_killed : forall c code fs c',
  sstep segs c [ExitEv code fs] (SNext c') ->
  m_halted (cfg_model c') = Some code ->
  m_killed (cfg_model c') = None.
Proof.
  intros c code fs c' Hss Hh.
  destruct (sstep_next_halts_by_exit segs c [ExitEv code fs] c' Hss)
    as [Hnone | [(evs0 & code' & Hevs & Hh' & Hk) | (evs0 & sig & Hevs & Hk)]].
  - congruence.
  - exact Hk.
  - exfalso. destruct evs0 as [|e evs0]; cbn in Hevs.
    + discriminate Hevs.
    + injection Hevs as He Htl. destruct evs0; discriminate Htl.
Qed.

End Halts.
