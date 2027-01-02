(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem MState Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
Open Scope Z_scope.

Definition regions (p b : Z) := [(p, p + 4); (b, b + 4)].

Definition cells segs (p b : Z) (jp jb : word)
    (v pending count : Z) (m : heap) :=
  rw_cells segs m p [C4 (if v =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)] /\
  rw_cells segs m b [C4 (if v =? Z_STREAM_ERROR then jb else Z_to_bv 64 count)].
