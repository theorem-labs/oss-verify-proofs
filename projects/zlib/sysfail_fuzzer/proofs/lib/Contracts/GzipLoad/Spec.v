(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBytes Require Export Spec.
Local Open Scope Z_scope.

Inductive target := Input | Output | Direct (capacity : Z).
Definition model mode (g : gzst) : program := fun hk =>
  let load := GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk in
  match mode with
  | Input => load g (gz_size g - gz_avail_in g)
  | Output => load (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (2 * gz_size g)
  | Direct n => load g n
  end.
Definition contract mode (L : layout) := Ports.contract (ports L) (model mode).
Definition call mode (L : layout) := Ports.call (ports L) (model mode).
Definition shared mode {I : Type} (images : I -> layout) :=
  Ports.shared (model mode) (fun i => ports (images i)).
