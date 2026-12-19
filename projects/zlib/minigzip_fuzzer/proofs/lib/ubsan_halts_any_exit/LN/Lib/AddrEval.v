(* addr! e : the value of an address expression, computed at elaboration (a literal in the elaborated term).
   e is always read in Z_scope (files that open bv_scope would otherwise read its + as bitvector addition).
   waddr! e : the same value as a WORD numeral, built exactly as a bv numeral elaborates (@BV 64 v (I <: BvWf 64 v)),
   so that stepping, which produces numerals, matches it syntactically (a Z_to_bv application would not). *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Notation "'addr!' e" := (ltac:(let v := eval vm_compute in (e%Z : Z) in exact v))
  (at level 10, e at level 0, only parsing).
Notation "'waddr!' e" := (ltac:(let v := eval vm_compute in (e%Z : Z) in exact (@BV 64 v (I <: BvWf 64 v))))
  (at level 10, e at level 0, only parsing).
