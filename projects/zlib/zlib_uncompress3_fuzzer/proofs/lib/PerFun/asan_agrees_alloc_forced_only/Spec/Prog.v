(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Prog.v, SHA-256
   2386cdacff10fb31a1a8159d13623b24144e33ec30e23496e802f2be5a8b4bcd; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Prog.v, SHA-256
   bd1ab33de3a3de080868018647e6016f9c68ae6a823a5a84280ac72772c97488; with the module paths of this target. *)

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MachineSteps_MStateAndPropExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MachineSteps_MStateAndPropExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  ITree
  Nodes Decode RegsEquivAnd2More InitMem.
Import MemAnd3More.Mem MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree MallocAnd3More ClientAndClientDecide Harness AsanProgDepsAnd2More.
Import Prelim StdioAnd5More.Monad STree MallocAnd3More.Malloc StdioAnd5More.Stdio ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More.
Export KStepAnd2More.PState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Export
  ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.


Local Notation MP := (StdioAnd5More.Monad.M PState).

Definition io : IOStyle PState := io_S ps_so set_so_ps.

Definition fuzz_one : list Z -> MP Z := Harness.fuzz_one raw_malloc raw_free ClientAndClientDecide.Client.script.
Definition run (cfg : Z) (payload : list Z) : MP Z :=
  AsanProgDepsAnd2More.Adapter.target_run raw_malloc raw_free fuzz_one (io_emit io) cfg payload.
Definition alloc_init : Z -> MP unit := AsanProgDepsAnd2More.Adapter.target_alloc_init.
Definition alloc_count : MP Z := AsanProgDepsAnd2More.Adapter.target_alloc_count.

Definition startup : MP unit := _ <- msys NSetTid dec_set_tid ;; mret tt.

Definition argv_Z (argv : list (list byte)) : list (list Z) := map (map bv_unsigned) argv.

