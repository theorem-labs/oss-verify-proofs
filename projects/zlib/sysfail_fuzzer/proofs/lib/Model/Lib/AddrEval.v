(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Notation "'addr!' e" := (ltac:(let v := eval vm_compute in (e%Z : Z) in exact v))
  (at level 10, e at level 0, only parsing).
Notation "'waddr!' e" := (ltac:(let v := eval vm_compute in (e%Z : Z) in exact (@BV 64 v (I <: BvWf 64 v))))
  (at level 10, e at level 0, only parsing).
