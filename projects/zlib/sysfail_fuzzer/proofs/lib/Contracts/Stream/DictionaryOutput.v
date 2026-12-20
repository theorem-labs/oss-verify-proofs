(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
Open Scope Z_scope.

Definition returned segs (m : heap) ptr len capacity old_len status bytes :=
  rw_cells segs m len [C4 (if status =? Z_OK then Z_to_bv 64 (zlength bytes) else old_len)]
  /\ zlength bytes <= capacity /\ Forall (fun b => 0 <= b < 256) bytes
  /\ exists rest, rw_cells segs m ptr
      [CB (length bytes) (Stdio.to_bytes bytes); CB (Z.to_nat (capacity - zlength bytes)) rest].
