(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Inspect.
Open Scope Z_scope.

Record request := inputs {
  present : bool; mode : Z; fd : Z; available : Z; system : SysState.sysS; errno : Z
}.

Inductive result := Skipped | Sought (offset error : Z) (after : SysState.sysS).
Definition offset_value mode available r :=
  if r =? -1 then -1 else if mode =? GZ_READ then r - available else r.
Definition model (i : request) :=
  if present i && ((mode i =? GZ_READ) || (mode i =? GZ_WRITE)) then
    let '(r, e, next) := SysState.sys_lseek (system i) (errno i) (fd i) 0 1 in
    Sought (offset_value (mode i) (available i) r) e next
  else Skipped.
Definition answer v := match v with Skipped => -1 | Sought r _ _ => r end.

Definition layout := Write.layout request result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Inspect.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
