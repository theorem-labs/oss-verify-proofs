(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require NodeObs GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzObsA.

Definition gnstepAW (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  NodeObs.fdfs_node n = true /\ nstep n mo rsp mo' evs /\ nsafe n mo.




