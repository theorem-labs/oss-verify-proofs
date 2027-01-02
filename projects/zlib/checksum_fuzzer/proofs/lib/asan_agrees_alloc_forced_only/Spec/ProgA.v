(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad Stdio
  ProgramModel Driver.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Record AAlloc : Type := mkAAlloc {
  ASt : Type;
  aptr : Type;
  amalloc : Z -> Monad.M ASt (option aptr);
  afree : aptr -> Monad.M ASt unit;
  aannot : aptr -> Z -> Z -> Z -> Monad.M ASt unit;
  aptr_addr : ASt -> aptr -> Z;
  a_so : ASt -> stdout_st;
  a_set_so : stdout_st -> ASt -> ASt
}.


Section ProgA.
Variable A : AAlloc.
Local Notation MA := (Monad.M (ASt A)).

Definition ioA : IOStyle (ASt A) := io_S (a_so A) (a_set_so A).

Definition fuzz_oneA : list Z -> MA Z := ProgramModel.Harness.fuzz_one.
Definition runA (cfg : Z) (payload : list Z) : MA Z :=
  ProgramModel.Adapter.target_run (amalloc A) (afree A) fuzz_oneA (io_emit ioA) cfg payload.
Definition alloc_initA : Z -> MA unit := ProgramModel.Adapter.target_alloc_init.
Definition alloc_countA : MA Z := ProgramModel.Adapter.target_alloc_count.

Definition progA_main (rs : Z) (argv : list (list Z)) : MA Empty_set :=
  code <- main_model ioA (amalloc A) (afree A) rs alloc_initA runA alloc_countA argv ;;
  exit_model ioA code.

Definition progA_tree (s0 : ASt A) (rs : Z) (argv : list (list Z)) : itree node (exc unit) :=
  ebind (progA_main rs argv s0) (fun p => match fst p : Empty_set with end).

End ProgA.
