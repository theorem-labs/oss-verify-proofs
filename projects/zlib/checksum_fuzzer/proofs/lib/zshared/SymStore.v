(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: StoreFast.transport_chunks_with's steps run after a new rule that moves cells at
   section-variable addresses past a stack store by their range facts, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StoreFast.v (lines 253-258, 286-288:
   transport_chunks_with_sc, transport_chunks_with), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; a ZRG fact is found
   by its form, so that its lower end can be a section variable. *)
(* Modified by Theorem Labs, 2026-12: the tactics zrg_stack and zrg_transport are removed, and transport_chunks_with_sym
   calls transport_chunks_with_body of Lib/StoreFast.v in place of a copy of its text; comments are reworded, and those
   on the removed tactics are removed. *)
(* Modified by Theorem Labs, 2026-12: 2 comments are reworded; 1 comment is removed. *)
(* SymStore.v (shared walk): a store past the cells at section-variable addresses.
   In a walk of one build a store moves each cell fact (rw_cells, ro_cells) past it: a cell at a literal address by
   computation against the store's bounds (tr_lit, with a kept fact on the hull of the literal cells, for which lia
   runs once for each written chunk).  In a shared walk a GOT or runtime cell is at [Y + k], Y a section variable with
   a range fact (ZRG: [lo <= Y /\ Y + margin <= hi]).  The kept facts of Lib/Tac.v (chunk_apart) move such a cell too:
   lia proves once for the written chunk and the cell that they do not overlap.  So [transport_chunks_with_sym], the
   shared walks' name for the step that moves the chunks past a store, is StoreFast's own body. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
Open Scope Z_scope.

(* zrg_cell_hi m: the upper end [hi] of a range fact [lo <= Y /\ Y + n <= hi] of a cell of [m], with Y the leftmost
   term of the cell's address; it fails when no cell has such a fact.  The lower end [lo] is any term, so that it can
   be a section variable.  So a buffer's bounds match too: in a walk without ZRG cells they can cost a failing tlia,
   once for each base address (SymStore2's zrg_ims).  No [is_var Y; ..] stands before the inner lazymatch, since a
   tactic sequence returns no term. *)
Ltac zrg_cell_hi m :=
  match goal with
  | _ : rw_cells _ m ?A2 _ |- _ =>
      let Y := leftmost A2 in
      lazymatch goal with _ : (?L <= Y /\ Y + _ <= ?hi)%Z |- _ => constr:(hi) end
  | _ : ro_cells _ m ?A2 _ |- _ =>
      let Y := leftmost A2 in
      lazymatch goal with _ : (?L <= Y /\ Y + _ <= ?hi)%Z |- _ => constr:(hi) end
  end.

Ltac transport_chunks_with_sym segs m a bs n Hn Ha Hl := transport_chunks_with_body segs m a bs n Hn Ha Hl.
