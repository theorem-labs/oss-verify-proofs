(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/MustExitTree.v, SHA-256
   8c22f90f23e8e0a20b6dff70b3230e5c07e02923d6be9555fbaa0cffc8cadfae: it loads the files of this folder; the lemmas
   msteps_must_exit and tree_at_must_exit_in, which no proof uses, are taken out. *)

From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Exec ITree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Section MustExitTree.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.
Hypothesis NS : node_sound node segs at_node nstep nexit minv nsafe.
Variable S : list word.

Definition exits_ok : Prop :=
  forall n ms mo code mo', at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
    nexit n mo code mo' -> In code S /\ m_killed mo' = None.
Hypothesis EX : exits_ok.

Local Notation ME c := (must_exit_in_at segs S c).
Local Notation tree_at := (ITree.tree_at segs at_node nstep minv nsafe).

End MustExitTree.
